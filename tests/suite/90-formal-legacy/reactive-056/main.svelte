<script>
	let a = 3;
	let b = 1;
	let p = 0;
	let q = 0;
	let r = 0;
	let s = 0;
	$: {
		console.log('s0', q, s);
		s = (q + 2) % 3;
	}
	$: {
		console.log('s1');
	}
	$: {
		console.log('s2', b, s, q, p);
		r = (s + q + p + 2) % 4;
	}
	$: {
		console.log('s3', s, a);
		q = a + 3;
	}
	$: {
		console.log('s4', r, a, b);
		p = (a + b + 3) % 2;
	}
	const steps = [
		() => { a = 0; },
		() => { b = 5; a = 3; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q} r={r} s={s}</output>
<button on:click={() => steps[step++]()}>next</button>
