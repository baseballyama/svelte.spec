<script>
	let a = 3;
	let b = 2;
	let c = 1;
	let p = 0;
	let q = 0;
	$: {
		console.log('s0', p, a);
		q = (p + a + 1) % 4;
	}
	$: {
		console.log('s1', c);
		p = c + 1;
	}
	const steps = [
		() => { c = 4; },
		() => { b = 2; c = 3; },
		() => { c = 3; },
		() => { b = 3; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q}</output>
<button on:click={() => steps[step++]()}>next</button>
