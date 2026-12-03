<script>
	let a = 1;
	let b = 2;
	let c = 2;
	let p = 0;
	let q = 0;
	$: {
		console.log('s0', c, a);
		p = c + a + 2;
		q = (a + 1) % 4;
	}
	$: {
		console.log('s1');
	}
	const steps = [
		() => { c = 3; a = 0; },
		() => { a = 1; },
		() => { a = 1; },
		() => { c = 3; a = 5; },
	];
	let step = 0;
</script>

<output>a={a} b={b} c={c} p={p} q={q}</output>
<button on:click={() => steps[step++]()}>next</button>
