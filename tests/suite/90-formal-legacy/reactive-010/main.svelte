<script>
	let a = 2;
	let b = 0;
	let p = 0;
	let q = 0;
	let r = 0;
	$: {
		console.log('s0');
	}
	$: {
		console.log('s1', b, a);
		q = (b + a + 0) % 2;
	}
	$: {
		console.log('s2', b);
		p = b + 1;
	}
	$: {
		console.log('s3', p, q);
		r = (p + q + 1) % 4;
	}
	const steps = [
		() => { a = 2; },
		() => { b = 2; b = 3; },
		() => { a = 0; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q} r={r}</output>
<button on:click={() => steps[step++]()}>next</button>
