<script>
	let a = 3;
	let b = 3;
	let c = 0;
	let p = 0;
	let q = 0;
	$: {
		console.log('s0', b);
		p = b + 1;
	}
	$: {
		console.log('s1', a);
		q = (a + 0) % 2;
	}
	const steps = [
		() => { c = 0; },
		() => { a = 5; },
		() => { c = 2; },
		() => { b = 5; b = 4; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q}</output>
<button on:click={() => steps[step++]()}>next</button>
