<script>
	let a = 2;
	let b = 3;
	let c = 0;
	let p = 0;
	$: {
		console.log('s0', b);
		p = (b + 0) % 2;
	}
	const steps = [
		() => { b = 1; c = 5; },
		() => { c = 5; c = 5; },
		() => { a = 5; },
		() => { c = 3; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p}</output>
<button on:click={() => steps[step++]()}>next</button>
