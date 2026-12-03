<script>
	let a = 2;
	let b = 2;
	let p = 0;
	let q = 0;
	let r = 0;
	$: {
		console.log('s0', a);
		p = (a + 1) % 3;
		q = a + 3;
		r = a + 2;
	}
	const steps = [
		() => { b = 4; b = 2; },
		() => { b = 1; a = 5; },
		() => { b = 3; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q} r={r}</output>
<button on:click={() => steps[step++]()}>next</button>
