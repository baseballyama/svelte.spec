<script>
	let a = 1;
	let b = 3;
	let p = 0;
	let q = 0;
	$: {
		console.log('s0', b, a);
	}
	$: {
		console.log('s1', p, a);
		p = p + a + 3;
	}
	$: {
		console.log('s2', p, b, a);
		q = p + a + 1;
	}
	const steps = [
		() => { a = 3; b = 0; },
		() => { a = 0; b = 2; },
		() => { b = 2; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q}</output>
<button on:click={() => steps[step++]()}>next</button>
