<script>
	let a = 1;
	let b = 2;
	let c = 3;
	let p = 0;
	let q = 0;
	let r = 0;
	$: {
		console.log('s0', b, a, c);
		p = a + c + 2;
		q = b + 1;
		r = (b + a + 0) % 2;
	}
	const steps = [
		() => { c = 5; },
		() => { c = 4; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q} r={r}</output>
<button on:click={() => steps[step++]()}>next</button>
