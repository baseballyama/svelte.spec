<script>
	let a = 2;
	let b = 3;
	let c = 2;
	let p = 0;
	$: {
		console.log('s0', a);
		p = a + 0;
	}
	const steps = [
		() => { a = 0; b = 3; },
		() => { b = 3; },
		() => { a = 0; c = 4; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p}</output>
<button on:click={() => steps[step++]()}>next</button>
