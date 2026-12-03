<script>
	let a = 3;
	let b = 0;
	let c = 2;
	let p = 0;
	let q = 0;
	let r = 0;
	$: {
		console.log('s0', c);
		q = c + 3;
		r = c + 2;
	}
	$: {
		console.log('s1', b);
		p = b + 0;
	}
	const steps = [
		() => { c = 3; c = 4; },
		() => { b = 5; b = 1; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q} r={r}</output>
<button on:click={() => steps[step++]()}>next</button>
