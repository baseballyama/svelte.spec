<script>
	let a = 0;
	let b = 2;
	let p = 0;
	let q = 0;
	let r = 0;
	$: {
		console.log('s0', a);
	}
	$: {
		console.log('s1', a, b);
		p = a + b + 2;
		q = (a + b + 2) % 2;
		r = b + 2;
	}
	const steps = [
		() => { b = 1; },
		() => { b = 2; b = 0; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q} r={r}</output>
<button on:click={() => steps[step++]()}>next</button>
