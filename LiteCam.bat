@echo off
chcp 65001 >nul
setlocal
cd /d "%~dp0"
title LiteCam - запуск

rem Ищем uv: в PATH или там, куда его ставит официальный установщик
set "UV="
for %%X in (uv.exe) do set "UV=%%~$PATH:X"
if not defined UV if exist "%USERPROFILE%\.local\bin\uv.exe" set "UV=%USERPROFILE%\.local\bin\uv.exe"
if defined UV goto :prepare

echo Для работы программы нужен uv - бесплатная программа, которая сама скачает Python и библиотеки.
echo Сайт: https://astral.sh/uv  - ставится в папку пользователя, права администратора не нужны.
echo.
choice /C YN /M "Установить uv сейчас? Y - да, N - нет"
if errorlevel 2 goto :eof
echo.
powershell -NoProfile -ExecutionPolicy Bypass -Command "irm https://astral.sh/uv/install.ps1 | iex"
if exist "%USERPROFILE%\.local\bin\uv.exe" set "UV=%USERPROFILE%\.local\bin\uv.exe"
if defined UV goto :prepare
echo.
echo Не удалось установить uv. Проверь интернет и запусти этот файл ещё раз.
pause
goto :eof

:prepare
echo Подготовка... При первом запуске скачиваются Python и библиотеки, это около минуты.
"%UV%" sync --script LiteCam.pyw -q
if errorlevel 1 goto :failed

rem uvw - тот же uv, но без чёрного окна; программа откроется отдельно, это окно закроется
set "UVW=%UV:uv.exe=uvw.exe%"
if not exist "%UVW%" set "UVW=%UV%"
start "" "%UVW%" run LiteCam.pyw
goto :eof

:failed
echo.
echo Не удалось скачать библиотеки. Проверь интернет и запусти этот файл ещё раз.
pause
