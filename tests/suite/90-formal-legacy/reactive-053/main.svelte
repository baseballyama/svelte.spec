<script>
	let a = 0;
	let b = 0;
	let c = 3;
	let p = 0;
	let q = 0;
	let r = 0;
	let s = 0;
	$: {
		console.log('s0', r, p);
	}
	$: {
		console.log('s1', b);
		p = b + 3;
	}
	$: {
		console.log('s2', b, q, a, r);
		q = a + r + 0;
	}
	$: {
		console.log('s3', a, p);
		r = (a + 1) % 2;
		s = a + p + 2;
	}
	const steps = [
		() => { c = 4; a = 1; },
		() => { a = 5; c = 3; },
		() => { c = 1; b = 1; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q} r={r} s={s}</output>
<button on:click={() => steps[step++]()}>next</button>
