<script>
	let data = $state({ n: 1, in: { m: 2 } });
	let copy = $state.snapshot(data);
	let inner = $state.snapshot(data.in);
	let step = (_) => {
		const s = $state.snapshot(data);
		(data.n = (data.n + 1));
		return s.n;
	};
	data.n = 10;
	data.in.m = 20;
</script>

<p>{copy.n} {copy.in.m} {inner.m} {step()} {data.n}</p>
