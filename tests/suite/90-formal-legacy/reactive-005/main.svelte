<script>
	let a = 3;
	let b = 2;
	let p = 0;
	let q = 0;
	let r = 0;
	let s = 0;
	$: {
		console.log('s0', a);
		p = a + 1;
		q = a + 0;
		r = (a + 0) % 3;
		s = (a + 0) % 3;
	}
	const steps = [
		() => { b = 0; },
		() => { b = 3; b = 0; },
		() => { b = 0; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q} r={r} s={s}</output>
<button on:click={() => steps[step++]()}>next</button>
