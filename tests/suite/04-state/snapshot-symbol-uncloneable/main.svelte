<script>
	const sym = Symbol('s');
	const s = $state({ a: sym, b: 1, f() {} });
	function snap() {
		return $state.snapshot(s);
	}
	const copy = snap();
</script>

<p>{copy.a === sym} {copy.b} {typeof copy.f} {copy === s}</p>
