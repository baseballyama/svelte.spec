<script>
	let a = 3;
	let b = 0;
	let c = 1;
	let p = 0;
	let q = 0;
	let r = 0;
	$: {
		console.log('s0');
	}
	$: {
		console.log('s1');
	}
	$: {
		console.log('s2', b, a, q);
		r = b + a + q + 0;
	}
	$: {
		console.log('s3', r, c);
		q = r + 3;
	}
	$: {
		console.log('s4', a, q, c);
		p = (a + q + c + 3) % 4;
	}
	const steps = [
		() => { c = 1; a = 0; },
		() => { b = 1; },
		() => { a = 5; c = 3; },
		() => { a = 2; a = 1; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q} r={r}</output>
<button on:click={() => steps[step++]()}>next</button>
