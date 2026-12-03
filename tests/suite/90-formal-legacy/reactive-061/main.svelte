<script>
	let a = 3;
	let b = 2;
	let c = 2;
	let p = 0;
	$: {
		console.log('s0');
	}
	$: {
		console.log('s1');
	}
	$: {
		console.log('s2', c, a, b);
		p = (a + 1) % 3;
	}
	const steps = [
		() => { c = 4; a = 5; },
		() => { b = 5; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p}</output>
<button on:click={() => steps[step++]()}>next</button>
