<script>
	let a = 1;
	let b = 2;
	let c = 0;
	let p = 0;
	$: {
		console.log('s0', b);
		p = (b + 0) % 2;
	}
	const steps = [
		() => { b = 2; },
		() => { b = 5; a = 3; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p}</output>
<button on:click={() => steps[step++]()}>next</button>
