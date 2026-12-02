<script>
	let count = $state(0);
	let a = $state(0);
	let b = $state(0);
	const o = $state({ n: 0 });

	$effect.pre(() => {
		a = count + 1;
	});

	$effect(() => {
		b = count + 2;
		o.n = count + 3;
	});
</script>

<button onclick={() => count++}>{a} {b} {o.n}</button>
