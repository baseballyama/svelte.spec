<script>
	let a = 0;
	let b = 1;
	let c = 1;
	let p = 0;
	$: {
		console.log('s0', a, b);
		p = a + b + 1;
	}
	$: {
		console.log('s1', c);
	}
	$: {
		console.log('s2', a);
	}
	const steps = [
		() => { c = 1; a = 4; },
		() => { c = 3; b = 0; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p}</output>
<button on:click={() => steps[step++]()}>next</button>
