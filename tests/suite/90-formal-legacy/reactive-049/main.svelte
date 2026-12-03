<script>
	let a = 3;
	let b = 3;
	let p = 0;
	let q = 0;
	let r = 0;
	let s = 0;
	$: {
		console.log('s0', q);
	}
	$: {
		console.log('s1', a);
		p = a + 1;
		q = (a + 0) % 2;
		r = a + 3;
		s = (a + 3) % 3;
	}
	const steps = [
		() => { a = 4; a = 2; },
		() => { a = 1; a = 3; },
		() => { b = 0; b = 2; },
		() => { b = 1; a = 2; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q} r={r} s={s}</output>
<button on:click={() => steps[step++]()}>next</button>
