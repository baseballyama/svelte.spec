<script>
	let a = 2;
	let b = 0;
	let p = 0;
	let q = 0;
	let r = 0;
	let s = 0;
	$: {
		console.log('s0', p);
		q = (p + 2) % 2;
	}
	$: {
		console.log('s1', r);
	}
	$: {
		console.log('s2', a, r);
		r = (a + r + 1) % 3;
	}
	$: {
		console.log('s3', r);
	}
	$: {
		console.log('s4', b);
		p = b + 2;
		s = (b + 3) % 3;
	}
	const steps = [
		() => { a = 1; b = 0; },
		() => { b = 2; b = 5; },
		() => { a = 3; a = 1; },
		() => { b = 3; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q} r={r} s={s}</output>
<button on:click={() => steps[step++]()}>next</button>
