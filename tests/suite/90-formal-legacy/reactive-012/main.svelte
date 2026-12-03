<script>
	let a = 0;
	let b = 3;
	let c = 2;
	let p = 0;
	let q = 0;
	let r = 0;
	let s = 0;
	$: {
		console.log('s0', a, s, q);
		r = a + 1;
	}
	$: {
		console.log('s1');
	}
	$: {
		console.log('s2', a, r);
	}
	$: {
		console.log('s3', a, s, c);
		p = (a + s + c + 2) % 2;
	}
	$: {
		console.log('s4', p, c);
		s = p + 3;
	}
	$: {
		console.log('s5', c, b);
		q = b + 1;
	}
	const steps = [
		() => { c = 3; },
		() => { a = 3; b = 0; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q} r={r} s={s}</output>
<button on:click={() => steps[step++]()}>next</button>
