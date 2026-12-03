<script>
	let a = 3;
	let b = 0;
	let p = 0;
	let q = 0;
	$: {
		console.log('s0');
	}
	$: {
		console.log('s1', a);
	}
	$: {
		console.log('s2', b, a);
		p = (b + a + 2) % 3;
		q = (b + a + 0) % 2;
	}
	const steps = [
		() => { b = 3; b = 5; },
		() => { b = 3; b = 3; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q}</output>
<button on:click={() => steps[step++]()}>next</button>
