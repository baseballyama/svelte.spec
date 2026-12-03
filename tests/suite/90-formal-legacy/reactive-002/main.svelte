<script>
	let a = 1;
	let b = 2;
	let c = 3;
	let p = 0;
	$: {
		console.log('s0', b);
	}
	$: {
		console.log('s1');
	}
	$: {
		console.log('s2', c, a, b);
		p = (c + a + 1) % 2;
	}
	const steps = [
		() => { b = 3; },
		() => { a = 4; b = 4; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p}</output>
<button on:click={() => steps[step++]()}>next</button>
