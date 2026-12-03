<script>
	let a = 0;
	let b = 2;
	let c = 3;
	let p = 0;
	let q = 0;
	let r = 0;
	$: {
		console.log('s0', a, p, q);
		r = a + 0;
	}
	$: {
		console.log('s1', b, c, q);
		p = c + q + 1;
	}
	$: {
		console.log('s2', p, r);
	}
	$: {
		console.log('s3', r, a);
		q = r + 0;
	}
	const steps = [
		() => { c = 4; },
		() => { a = 3; b = 0; },
		() => { c = 1; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q} r={r}</output>
<button on:click={() => steps[step++]()}>next</button>
