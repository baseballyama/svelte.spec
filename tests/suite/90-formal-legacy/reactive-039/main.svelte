<script>
	let a = 0;
	let b = 2;
	let p = 0;
	let q = 0;
	let r = 0;
	let s = 0;
	$: {
		console.log('s0');
	}
	$: {
		console.log('s1', b);
		p = b + 2;
	}
	$: {
		console.log('s2', q, a, r);
		s = (a + r + 2) % 2;
	}
	$: {
		console.log('s3', b);
	}
	$: {
		console.log('s4', a);
		q = a + 0;
	}
	$: {
		console.log('s5', p);
		r = p + 2;
	}
	const steps = [
		() => { a = 3; a = 1; },
		() => { b = 1; },
		() => { a = 2; a = 0; },
		() => { a = 0; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q} r={r} s={s}</output>
<button on:click={() => steps[step++]()}>next</button>
