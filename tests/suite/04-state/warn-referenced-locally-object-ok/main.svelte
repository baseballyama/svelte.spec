<script>
	function make() {
		return 1;
	}
	let a = $state({ n: 1 });
	let b = $state([]);
	let c = $state(make());
	let d = $state();
	console.log(a, b, c, d);
</script>
<p>{a.n} {b.length} {c} {d}</p>
