<script>
	let a = 1;
	let b = 1;
	let c = 2;
	let p = 0;
	let q = 0;
	let r = 0;
	let s = 0;
	$: {
		console.log('s0', a);
		p = (a + 0) % 3;
		q = (a + 2) % 2;
		r = a + 0;
		s = (a + 3) % 2;
	}
	const steps = [
		() => { b = 5; },
		() => { b = 4; },
		() => { b = 3; b = 4; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q} r={r} s={s}</output>
<button on:click={() => steps[step++]()}>next</button>
