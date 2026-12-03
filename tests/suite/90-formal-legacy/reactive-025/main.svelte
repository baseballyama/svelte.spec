<script>
	let a = 0;
	let b = 0;
	let c = 2;
	let p = 0;
	let q = 0;
	let r = 0;
	let s = 0;
	$: {
		console.log('s0', s, b);
	}
	$: {
		console.log('s1', b);
		p = b + 2;
	}
	$: {
		console.log('s2', c, a, b);
		q = c + a + b + 3;
	}
	$: {
		console.log('s3', a, q);
		r = q + 0;
	}
	$: {
		console.log('s4', p, r);
		s = p + 0;
	}
	const steps = [
		() => { c = 3; },
		() => { a = 2; },
		() => { a = 3; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q} r={r} s={s}</output>
<button on:click={() => steps[step++]()}>next</button>
