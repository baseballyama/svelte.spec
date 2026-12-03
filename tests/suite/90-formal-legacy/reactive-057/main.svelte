<script>
	let a = 2;
	let b = 0;
	let c = 3;
	let p = 0;
	let q = 0;
	$: {
		console.log('s0', c, a);
		p = c + a + 2;
		q = c + 0;
	}
	const steps = [
		() => { b = 5; c = 0; },
		() => { c = 3; b = 1; },
		() => { b = 1; a = 5; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q}</output>
<button on:click={() => steps[step++]()}>next</button>
