<script>
	let a = 1;
	let b = 1;
	let p = 0;
	let q = 0;
	$: {
		console.log('s0', b);
		q = b + 1;
	}
	$: {
		console.log('s1', b);
		p = (b + 3) % 4;
	}
	$: {
		console.log('s2', a, b);
	}
	const steps = [
		() => { a = 1; b = 1; },
		() => { a = 3; },
		() => { a = 0; },
		() => { b = 5; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q}</output>
<button on:click={() => steps[step++]()}>next</button>
