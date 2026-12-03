<script>
	let a = 3;
	let b = 3;
	let p = 0;
	$: {
		console.log('s0', a);
	}
	$: {
		console.log('s1', a, b);
		p = b + 3;
	}
	$: {
		console.log('s2', p, b);
	}
	const steps = [
		() => { a = 0; },
		() => { a = 3; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p}</output>
<button on:click={() => steps[step++]()}>next</button>
