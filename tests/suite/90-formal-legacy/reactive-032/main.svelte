<script>
	let a = 0;
	let b = 3;
	let c = 0;
	let p = 0;
	let q = 0;
	let r = 0;
	let s = 0;
	$: {
		console.log('s0', q);
		r = q + 2;
		s = (q + 2) % 4;
	}
	$: {
		console.log('s1', a);
		p = a + 2;
	}
	$: {
		console.log('s2', a, p, q);
		q = (a + q + 1) % 3;
	}
	$: {
		console.log('s3', c);
	}
	const steps = [
		() => { c = 0; },
		() => { b = 1; a = 0; },
		() => { b = 3; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q} r={r} s={s}</output>
<button on:click={() => steps[step++]()}>next</button>
