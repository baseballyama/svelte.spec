<script>
	let a = 2;
	let b = 1;
	let p = 0;
	let q = 0;
	let r = 0;
	$: {
		console.log('s0', a, q);
	}
	$: {
		console.log('s1', p);
	}
	$: {
		console.log('s2', a);
		q = (a + 0) % 3;
	}
	$: {
		console.log('s3', a, q);
		p = a + q + 2;
		r = q + 3;
	}
	const steps = [
		() => { a = 2; b = 5; },
		() => { a = 5; a = 2; },
		() => { a = 2; },
		() => { b = 5; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q} r={r}</output>
<button on:click={() => steps[step++]()}>next</button>
