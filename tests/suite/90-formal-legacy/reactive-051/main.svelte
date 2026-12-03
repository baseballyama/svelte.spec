<script>
	let a = 0;
	let b = 2;
	let p = 0;
	$: {
		console.log('s0', b);
	}
	$: {
		console.log('s1');
	}
	$: {
		console.log('s2', a, b);
		p = b + 3;
	}
	const steps = [
		() => { a = 0; },
		() => { a = 2; },
		() => { b = 5; },
		() => { b = 0; b = 5; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p}</output>
<button on:click={() => steps[step++]()}>next</button>
