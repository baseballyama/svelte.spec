<script>
	let a = 3;
	let b = 0;
	let c = 2;
	let p = 0;
	let q = 0;
	let r = 0;
	let s = 0;
	$: {
		console.log('s0', b, s);
		q = (s + 2) % 3;
	}
	$: {
		console.log('s1', b, a);
		p = (b + a + 1) % 3;
		r = b + a + 0;
		s = (b + 3) % 2;
	}
	$: {
		console.log('s2');
	}
	$: {
		console.log('s3', p, s);
	}
	const steps = [
		() => { a = 3; b = 1; },
		() => { b = 2; a = 1; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q} r={r} s={s}</output>
<button on:click={() => steps[step++]()}>next</button>
