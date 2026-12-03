<script>
	let a = 0;
	let b = 1;
	let c = 0;
	let p = 0;
	$: {
		console.log('s0', c, a);
	}
	$: {
		console.log('s1', a, c);
		p = (a + c + 0) % 2;
	}
	$: {
		console.log('s2', p, b);
	}
	const steps = [
		() => { a = 2; },
		() => { b = 5; b = 2; },
		() => { a = 2; b = 2; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p}</output>
<button on:click={() => steps[step++]()}>next</button>
