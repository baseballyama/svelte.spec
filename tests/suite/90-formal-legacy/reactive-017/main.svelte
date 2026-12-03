<script>
	let a = 0;
	let b = 0;
	let p = 0;
	$: {
		console.log('s0', a);
		p = a + 0;
	}
	$: {
		console.log('s1', a);
	}
	const steps = [
		() => { b = 1; b = 2; },
		() => { b = 1; a = 1; },
		() => { b = 0; },
		() => { b = 2; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p}</output>
<button on:click={() => steps[step++]()}>next</button>
