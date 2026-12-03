<script>
	let a = 2;
	let b = 2;
	let p = 0;
	let q = 0;
	$: {
		console.log('s0', a);
	}
	$: {
		console.log('s1', a);
	}
	$: {
		console.log('s2', b);
		p = (b + 1) % 3;
		q = b + 2;
	}
	const steps = [
		() => { a = 2; },
		() => { b = 4; },
		() => { b = 4; },
		() => { a = 5; a = 2; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p} q={q}</output>
<button on:click={() => steps[step++]()}>next</button>
