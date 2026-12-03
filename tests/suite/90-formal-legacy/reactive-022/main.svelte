<script>
	let a = 2;
	let b = 3;
	let p = 0;
	let q = 0;
	let r = 0;
	$: {
		console.log('s0', b);
		p = (b + 3) % 3;
		r = b + 1;
	}
	$: {
		console.log('s1', b, q, a);
		q = b + q + a + 3;
	}
	const steps = [
		() => { b = 3; a = 0; },
		() => { b = 4; b = 2; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q} r={r}</output>
<button on:click={() => steps[step++]()}>next</button>
