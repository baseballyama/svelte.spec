<script>
	let a = 2;
	let b = 1;
	let c = 2;
	let p = 0;
	let q = 0;
	let r = 0;
	$: {
		console.log('s0', a);
	}
	$: {
		console.log('s1', c);
		p = c + 3;
		q = c + 3;
		r = (c + 0) % 2;
	}
	$: {
		console.log('s2');
	}
	const steps = [
		() => { b = 4; },
		() => { a = 5; b = 2; },
		() => { b = 2; b = 4; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q} r={r}</output>
<button on:click={() => steps[step++]()}>next</button>
