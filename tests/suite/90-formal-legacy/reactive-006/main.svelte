<script>
	let a = 3;
	let b = 0;
	let c = 3;
	let p = 0;
	let q = 0;
	$: {
		console.log('s0', a);
		p = a + 1;
		q = a + 0;
	}
	const steps = [
		() => { b = 3; },
		() => { c = 0; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q}</output>
<button on:click={() => steps[step++]()}>next</button>
