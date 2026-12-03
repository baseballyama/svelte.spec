<script>
	let a = 2;
	let b = 1;
	let c = 1;
	let p = 0;
	let q = 0;
	let r = 0;
	$: {
		console.log('s0', b, a);
		p = a + 0;
	}
	$: {
		console.log('s1', q, a);
		q = (a + 1) % 4;
	}
	$: {
		console.log('s2', q, p);
		r = q + 3;
	}
	const steps = [
		() => { c = 1; a = 0; },
		() => { c = 1; },
		() => { a = 1; },
		() => { c = 1; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q} r={r}</output>
<button on:click={() => steps[step++]()}>next</button>
