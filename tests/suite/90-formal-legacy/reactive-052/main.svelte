<script>
	let a = 0;
	let b = 0;
	let c = 3;
	let p = 0;
	$: {
		console.log('s0', b, p, c);
		p = b + p + 0;
	}
	$: {
		console.log('s1', c);
	}
	const steps = [
		() => { c = 1; },
		() => { c = 0; b = 5; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p}</output>
<button on:click={() => steps[step++]()}>next</button>
