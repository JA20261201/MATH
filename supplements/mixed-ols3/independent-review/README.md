# Independent replay

See [written theorem and exact scope](Mixed-Precision-Independent-Review.md). The independent replay expects regenerated `comp1.txt` ... `comp9.txt` and `forms.txt`, not frozen binary products. First run `sh ../four-bit/replay.sh`, then pass the printed temporary replay directory as the single argument:

```
sh replay.sh /tmp/the-directory-printed-by-four-bit-replay
```

The supplied logs are exact independent runs. `SHA256SUMS` certifies the packet received before this README was added. There are no executables or private sources in this directory.
