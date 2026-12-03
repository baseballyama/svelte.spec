<script>
	let a = 3;
	let b = 2;
	let c = 0;
	let p = 0;
	let q = 0;
	let r = 0;
	$: {
		console.log('s0', b);
	}
	$: {
		console.log('s1', a, b);
		p = b + 0;
	}
	$: {
		console.log('s2', a);
		q = (a + 1) % 3;
		r = (a + 1) % 4;
	}
	const steps = [
		() => { b = 3; a = 4; },
		() => { c = 1; },
		() => { a = 1; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q} r={r}</output>
<button on:click={() => steps[step++]()}>next</button>
