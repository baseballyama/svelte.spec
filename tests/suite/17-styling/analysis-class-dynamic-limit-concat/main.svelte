<script>
	let a = $state(false), b = $state(false), c = $state(false), d = $state(false), e = $state(false);
	let n = $state(0);
</script>
<p class="{a ? 'a' : 'A'}{b ? 'b' : 'B'}{c ? 'c' : 'C'}{d ? 'd' : 'D'}{e ? 'e' : 'E'}">x</p>
<p class="x {n === 1 ? 'c1' : n === 2 ? 'c2' : n === 3 ? 'c3' : n === 4 ? 'c4' : n === 5 ? 'c5' : n === 6 ? 'c6' : n === 7 ? 'c7' : n === 8 ? 'c8' : n === 9 ? 'c9' : n === 10 ? 'c10' : n === 11 ? 'c11' : n === 12 ? 'c12' : n === 13 ? 'c13' : n === 14 ? 'c14' : n === 15 ? 'c15' : n === 16 ? 'c16' : n === 17 ? 'c17' : n === 18 ? 'c18' : n === 19 ? 'c19' : n === 20 ? 'c20' : 'c21'}">y</p>
<style>
.abcde { color: red; }
.ABCDE { color: red; }
.aBcDe { color: red; }
.a { color: red; }
.c21 { color: red; }
.zzz { color: red; }
</style>
