<script>
	let a = $state(null);
	let b = $state(NaN);
	let c = $state(0);
	let d = $state('');
	let e = $state(10n ** 20n);
	let f = $state('日本語 🎉');
	let g = $state(Number.MAX_SAFE_INTEGER);
	let h = $state.raw(Symbol.iterator);
</script>

<button onclick={() => {
	a = undefined;
	b = 1;
	c = -0;
	d = 'x';
	e += 1n;
	f = '';
	g = Infinity;
	h = null;
}}>change</button>
<output>{a === null} [{a}] {Number.isNaN(b)} {c} [{d}] {e} {f} {g} {typeof h}</output>
