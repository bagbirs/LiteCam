#define _CRT_SECURE_NO_WARNINGS
#include <windows.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <io.h>
#include <fcntl.h>

typedef int (__cdecl *fn_TUTK_SDK_Set_License_Key)(const char*);
typedef int (__cdecl *fn_IOTC_Initialize2)(unsigned short);
typedef int (__cdecl *fn_IOTC_DeInitialize)();
typedef int (__cdecl *fn_IOTC_Get_SessionID)();
typedef int (__cdecl *fn_IOTC_Connect_ByUID_Parallel)(const char*, int);
typedef void (__cdecl *fn_IOTC_Session_Close)(int);
typedef int (__cdecl *fn_IOTC_Search_Device_Start)(int, int);
typedef int (__cdecl *fn_IOTC_Search_Device_Result)(void*, int, int);
typedef int (__cdecl *fn_IOTC_Search_Device_Stop)();
typedef int (__cdecl *fn_avInitialize)(int);
typedef int (__cdecl *fn_avDeInitialize)();
typedef int (__cdecl *fn_avClientStartEx)(void*, void*);
typedef void (__cdecl *fn_avClientStop)(int);
typedef int (__cdecl *fn_avSendIOCtrl)(int, unsigned int, const char*, int);
typedef int (__cdecl *fn_avRecvIOCtrl)(int, unsigned int*, char*, int, unsigned int);
typedef int (__cdecl *fn_avRecvFrameData2)(int, char*, int, int*, int*, char*, int, int*, unsigned int*);

#pragma pack(push, 1)
struct AVClientStartInConfig {
    uint32_t cb;
    uint32_t iotc_session_id;
    uint8_t  iotc_channel_id;
    uint8_t  pad[3];
    uint32_t timeout_sec;
    const char* account;
    const char* password;
    int32_t  resend;
    int32_t  security_mode;
    int32_t  auth_type;
    uint32_t f24;
    uint32_t f28;
};
struct AVClientStartOutConfig {
    uint32_t cb;
    uint32_t server_type;
    int32_t  resend;
    uint32_t two_way_streaming;
    int32_t  sync_recv_data;
    int32_t  security_mode;
};
struct LanSearchInfo {
    char UID[21];
    char IP[16];
    uint16_t port;
    char Reserved;
    char DeviceName[132];
};
struct ListReq {
    uint64_t pad0;
    uint64_t ts;
    uint64_t pad1;
};
struct PlayReq {
    uint32_t cmd;
    uint32_t param;
    uint64_t ts;
    uint64_t reserved;
};
#pragma pack(pop)

static fn_TUTK_SDK_Set_License_Key pSetLic;
static fn_IOTC_Initialize2 pInit;
static fn_IOTC_DeInitialize pDeInit;
static fn_IOTC_Get_SessionID pGetSID;
static fn_IOTC_Connect_ByUID_Parallel pConn;
static fn_IOTC_Session_Close pClose;
static fn_IOTC_Search_Device_Start pSearchStart;
static fn_IOTC_Search_Device_Result pSearchRes;
static fn_IOTC_Search_Device_Stop pSearchStop;
static fn_avInitialize pAvInit;
static fn_avDeInitialize pAvDeInit;
static fn_avClientStartEx pAvStartEx;
static fn_avClientStop pAvStop;
static fn_avSendIOCtrl pSend;
static fn_avRecvIOCtrl pRecv;
static fn_avRecvFrameData2 pRecvFrame;

static const char* LIC = "AQAAAAz23JF3LejrsAkPzjVZ9cSHVXvsi8WfQIBihTg7GMzy8gHJEGbJWhLa05bxbkJS7PvgQtUH51nnNzXAoMGl3oEhf3b1HM3WGZTZzlT8D2kqhbFefTatdl/14h+ucrNkQxgWEWxhjjS7eKDt+2aw5dU95AcsWVvyHljWNDy5RvRcalo75+VY7h1/lO18ejWmSbIZTjowgcmInaNL+IH4vnEb";

static int load_tutk(const char* dll_dir) {
    SetDllDirectoryA(dll_dir);
    HMODULE iotc = LoadLibraryA("IOTCAPIs.dll");
    HMODULE av = LoadLibraryA("AVAPIs.dll");
    if (!iotc || !av) return -1;
    pSetLic = (fn_TUTK_SDK_Set_License_Key)GetProcAddress(iotc, "TUTK_SDK_Set_License_Key");
    pInit = (fn_IOTC_Initialize2)GetProcAddress(iotc, "IOTC_Initialize2");
    pDeInit = (fn_IOTC_DeInitialize)GetProcAddress(iotc, "IOTC_DeInitialize");
    pGetSID = (fn_IOTC_Get_SessionID)GetProcAddress(iotc, "IOTC_Get_SessionID");
    pConn = (fn_IOTC_Connect_ByUID_Parallel)GetProcAddress(iotc, "IOTC_Connect_ByUID_Parallel");
    pClose = (fn_IOTC_Session_Close)GetProcAddress(iotc, "IOTC_Session_Close");
    pSearchStart = (fn_IOTC_Search_Device_Start)GetProcAddress(iotc, "IOTC_Search_Device_Start");
    pSearchRes = (fn_IOTC_Search_Device_Result)GetProcAddress(iotc, "IOTC_Search_Device_Result");
    pSearchStop = (fn_IOTC_Search_Device_Stop)GetProcAddress(iotc, "IOTC_Search_Device_Stop");
    pAvInit = (fn_avInitialize)GetProcAddress(av, "avInitialize");
    pAvDeInit = (fn_avDeInitialize)GetProcAddress(av, "avDeInitialize");
    pAvStartEx = (fn_avClientStartEx)GetProcAddress(av, "avClientStartEx");
    pAvStop = (fn_avClientStop)GetProcAddress(av, "avClientStop");
    pSend = (fn_avSendIOCtrl)GetProcAddress(av, "avSendIOCtrl");
    pRecv = (fn_avRecvIOCtrl)GetProcAddress(av, "avRecvIOCtrl");
    pRecvFrame = (fn_avRecvFrameData2)GetProcAddress(av, "avRecvFrameData2");
    if (pSetLic) pSetLic(LIC);
    pInit(0);
    pAvInit(16);
    return 0;
}

static int connect_av(const char* uid, const char* user, const char* pwd, int* out_sid, int* out_av0, int* out_av1) {
    int sid = pGetSID();
    if (sid < 0) return sid;
    int cr = pConn(uid, sid);
    if (cr < 0) { pClose(sid); return cr; }
    AVClientStartInConfig inCfg = {0};
    inCfg.cb = sizeof(inCfg);
    inCfg.iotc_session_id = sid;
    inCfg.iotc_channel_id = 0;
    inCfg.timeout_sec = 8;
    inCfg.account = user;
    inCfg.password = pwd;
    inCfg.resend = 1;
    inCfg.security_mode = 2;
    AVClientStartOutConfig outCfg = {0};
    outCfg.cb = sizeof(outCfg);
    int av0 = pAvStartEx(&inCfg, &outCfg);
    if (av0 < 0) { pClose(sid); return av0; }
    int av1 = -1;
    if (out_av1) {
        inCfg.iotc_channel_id = 1;
        av1 = pAvStartEx(&inCfg, &outCfg);
    }
    *out_sid = sid;
    *out_av0 = av0;
    if (out_av1) *out_av1 = av1;
    return 0;
}

static int emit_frame(int av_h, int ch_id, char* fbuf, int buf_sz) {
    char finfo[64];
    int outSize = 0, actualSize = 0, infoSize = 0;
    unsigned int fidx = 0;
    int fr = pRecvFrame(av_h, fbuf, buf_sz, &outSize, &actualSize, finfo, sizeof(finfo), &infoSize, &fidx);
    if (fr > 0) {
        uint32_t pts = (infoSize >= 12) ? *(uint32_t*)(finfo + 8) : 0;
        uint32_t key = (infoSize >= 3) ? (uint8_t)finfo[2] : 0;
        uint32_t flags = (key & 0xff) | ((uint32_t)(ch_id & 0xff) << 8);
        uint32_t hdr[3] = {(uint32_t)fr, pts, flags};
        if (fwrite(hdr, 12, 1, stdout) != 1 || fwrite(fbuf, fr, 1, stdout) != 1) {
            return -999;
        }
        return 1;
    }
    return fr;
}

int main(int argc, char** argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: tutk_bridge <dll_dir> <discover|list|play> ...\n");
        return 2;
    }
    const char* dll_dir = argv[1];
    const char* mode = argv[2];
    if (load_tutk(dll_dir) != 0) {
        fprintf(stderr, "Failed to load TUTK DLLs from %s\n", dll_dir);
        return 3;
    }

    if (strcmp(mode, "discover") == 0) {
        pSearchStart(1500, 300);
        Sleep(1200);
        LanSearchInfo infos[32] = {0};
        int n = pSearchRes(infos, 32, 0);
        for (int i = 0; i < n; i++) {
            printf("%s\t%s\n", infos[i].UID, infos[i].IP);
        }
        pSearchStop();
    } else if (strcmp(mode, "list") == 0 && argc >= 7) {
        const char* uid = argv[3];
        const char* user = argv[4];
        const char* pwd = argv[5];
        uint64_t ts = _strtoui64(argv[6], NULL, 10);
        int sid = -1, av0 = -1, av1 = -1;
        int rc = connect_av(uid, user, pwd, &sid, &av0, &av1);
        if (rc < 0) {
            fprintf(stderr, "connect error %d\n", rc);
            pAvDeInit(); pDeInit();
            return 4;
        }
        ListReq req = {0, ts, 0};
        pSend(av0, 66328, (const char*)&req, sizeof(req));
        char buf[65536];
        unsigned int ioType = 0;
        for (int tries = 0; tries < 5; tries++) {
            int r = pRecv(av0, &ioType, buf, sizeof(buf), 2000);
            if (r >= 16 && ioType == 66329) {
                uint32_t cnt = *(uint32_t*)(buf + 4);
                for (uint32_t i = 0; i < cnt && 16 + (i + 1) * 16 <= (uint32_t)r; i++) {
                    uint8_t* rec = (uint8_t*)(buf + 16 + i * 16);
                    uint64_t rts = *(uint64_t*)rec;
                    uint16_t rtype = *(uint16_t*)(rec + 8);
                    uint16_t rdur = *(uint16_t*)(rec + 10);
                    printf("%llu\t%u\t%u\n", (unsigned long long)rts, rdur, rtype);
                }
                break;
            }
        }
        if (av1 >= 0) pAvStop(av1);
        pAvStop(av0);
        pClose(sid);
    } else if (strcmp(mode, "play") == 0 && argc >= 7) {
        const char* uid = argv[3];
        const char* user = argv[4];
        const char* pwd = argv[5];
        uint64_t ts = _strtoui64(argv[6], NULL, 10);
        int ch = (argc >= 8) ? atoi(argv[7]) : 2;      // 0=ch0, 1=ch1, 2=both
        int speed = (argc >= 9) ? atoi(argv[8]) : 1;   // 1, 4, 16
        _setmode(_fileno(stdout), _O_BINARY);

        int sid = -1, av0 = -1, av1 = -1;
        int rc = connect_av(uid, user, pwd, &sid, &av0, &av1);
        if (rc < 0) {
            fprintf(stderr, "connect error %d\n", rc);
            pAvDeInit(); pDeInit();
            return 4;
        }
        ListReq lreq = {0, ts, 0};
        pSend(av0, 66328, (const char*)&lreq, sizeof(lreq));
        char buf[65536];
        unsigned int ioType = 0;
        pRecv(av0, &ioType, buf, sizeof(buf), 2000);

        PlayReq preq = {16, 0, ts, 0};
        pSend(av0, 66332, (const char*)&preq, sizeof(preq));
        pRecv(av0, &ioType, buf, sizeof(buf), 3000);

        if (speed == 4 || speed == 16) {
            PlayReq sreq = {(uint32_t)(speed == 16 ? 23 : 22), 0, 0, 0};
            pSend(av0, 66332, (const char*)&sreq, sizeof(sreq));
            pRecv(av0, &ioType, buf, sizeof(buf), 2000);
        }

        char* fbuf = (char*)malloc(524288);
        int empty_loops = 0;
        while (empty_loops < 300) {
            int got = 0;
            if (ch == 0 || (ch == 2)) {
                int r0 = emit_frame(av0, 0, fbuf, 524288);
                if (r0 == -999) break;
                if (r0 > 0) got = 1;
            }
            if ((ch == 1 || ch == 2) && av1 >= 0) {
                int r1 = emit_frame(av1, 1, fbuf, 524288);
                if (r1 == -999) break;
                if (r1 > 0) got = 1;
            }
            if (got) {
                empty_loops = 0;
                fflush(stdout);
            } else {
                empty_loops++;
                Sleep(20);
            }
        }
        free(fbuf);
        preq.cmd = 1;
        pSend(av0, 66332, (const char*)&preq, sizeof(preq));
        if (av1 >= 0) pAvStop(av1);
        pAvStop(av0);
        pClose(sid);
    }
    pAvDeInit();
    pDeInit();
    return 0;
}
