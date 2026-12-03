<script>
	let a = 0;
	let b = 1;
	let c = 3;
	let p = 0;
	let q = 0;
	$: {
		console.log('s0', b);
		q = b + 1;
	}
	$: {
		console.log('s1', a, p, c);
		p = a + p + 2;
	}
	const steps = [
		() => { c = 3; a = 3; },
		() => { b = 5; b = 5; },
		() => { b = 1; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q}</output>
<button on:click={() => steps[step++]()}>next</button>
