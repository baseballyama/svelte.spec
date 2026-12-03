<script>
	let a = 1;
	let b = 0;
	let p = 0;
	$: {
		console.log('s0', b, a);
		p = b + a + 0;
	}
	const steps = [
		() => { a = 4; a = 1; },
		() => { b = 3; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p}</output>
<button on:click={() => steps[step++]()}>next</button>
