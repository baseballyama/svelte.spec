<script>
	let a = 3;
	let b = 2;
	let p = 0;
	let q = 0;
	let r = 0;
	$: {
		console.log('s0', a, b);
	}
	$: {
		console.log('s1', b, p);
		q = (b + p + 2) % 3;
		r = (p + 2) % 4;
	}
	$: {
		console.log('s2', r, b);
		p = (r + b + 2) % 2;
	}
	const steps = [
		() => { b = 0; a = 0; },
		() => { a = 0; b = 5; },
		() => { b = 3; },
		() => { a = 3; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q} r={r}</output>
<button on:click={() => steps[step++]()}>next</button>
