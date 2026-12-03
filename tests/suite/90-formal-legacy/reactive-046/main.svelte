<script>
	let a = 2;
	let b = 0;
	let c = 2;
	let p = 0;
	let q = 0;
	let r = 0;
	let s = 0;
	$: {
		console.log('s0');
	}
	$: {
		console.log('s1', s, c, p);
		q = s + p + 1;
		r = (c + 3) % 3;
	}
	$: {
		console.log('s2', q, b, p);
		p = q + p + 1;
		s = (q + b + p + 2) % 2;
	}
	const steps = [
		() => { a = 0; c = 4; },
		() => { c = 3; a = 0; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q} r={r} s={s}</output>
<button on:click={() => steps[step++]()}>next</button>
