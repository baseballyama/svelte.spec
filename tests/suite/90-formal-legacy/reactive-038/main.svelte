<script>
	let a = 1;
	let b = 2;
	let p = 0;
	let q = 0;
	let r = 0;
	let s = 0;
	$: {
		console.log('s0', a);
		p = (a + 0) % 2;
		r = a + 2;
		s = a + 3;
	}
	$: {
		console.log('s1', r);
		q = r + 2;
	}
	const steps = [
		() => { b = 1; },
		() => { a = 0; },
		() => { b = 3; },
		() => { a = 1; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q} r={r} s={s}</output>
<button on:click={() => steps[step++]()}>next</button>
