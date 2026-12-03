<script>
	let a = 1;
	let b = 2;
	let p = 0;
	let q = 0;
	let r = 0;
	$: {
		console.log('s0', p);
	}
	$: {
		console.log('s1', a, b);
		p = (a + 3) % 3;
		q = (a + 0) % 3;
		r = (a + b + 1) % 3;
	}
	const steps = [
		() => { b = 5; a = 5; },
		() => { b = 1; },
		() => { a = 4; b = 4; },
		() => { a = 2; a = 4; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q} r={r}</output>
<button on:click={() => steps[step++]()}>next</button>
