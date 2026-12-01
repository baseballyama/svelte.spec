<script>
	let a = $state(0);
	const b = $state({ n: 1 });
	var c = $state.raw([1]);
	let { d, e: [f] } = $state({ d: 1, e: [2] });
	let [g, ...h] = $state.raw([1, 2, 3]);

	function make() {
		let local = $state(0);
		if (local === 0) {
			const inner = $state.raw('x');
			return () => inner + local;
		}
	}

	for (let i = $state(0); i < 1; i++) {}

</script>
<p>{a} {b.n} {c} {d} {f} {g} {h} {make}</p>
