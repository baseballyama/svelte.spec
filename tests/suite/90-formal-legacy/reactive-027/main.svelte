<script>
	let a = 1;
	let b = 2;
	let p = 0;
	let q = 0;
	let r = 0;
	$: {
		console.log('s0', a);
		p = a + 1;
		q = (a + 2) % 3;
		r = a + 3;
	}
	const steps = [
		() => { b = 0; },
		() => { a = 0; a = 0; },
		() => { a = 3; b = 2; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q} r={r}</output>
<button on:click={() => steps[step++]()}>next</button>
