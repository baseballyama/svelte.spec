<script>
	let a = 2;
	let b = 0;
	let c = 0;
	let p = 0;
	let q = 0;
	let r = 0;
	let s = 0;
	$: {
		console.log('s0', c);
		p = (c + 0) % 2;
	}
	$: {
		console.log('s1', c);
	}
	$: {
		console.log('s2', a, b);
		r = b + 2;
	}
	$: {
		console.log('s3', q);
	}
	$: {
		console.log('s4', b, p);
		q = (b + p + 1) % 2;
		s = b + 0;
	}
	const steps = [
		() => { a = 1; },
		() => { b = 1; b = 0; },
		() => { c = 1; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q} r={r} s={s}</output>
<button on:click={() => steps[step++]()}>next</button>
