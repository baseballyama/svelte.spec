<script>
	let a = 1;
	let b = 1;
	let p = 0;
	$: {
		console.log('s0', b);
	}
	$: {
		console.log('s1', a, p);
	}
	$: {
		console.log('s2', a);
		p = a + 2;
	}
	const steps = [
		() => { a = 4; a = 3; },
		() => { a = 0; },
		() => { a = 3; },
		() => { b = 1; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p}</output>
<button on:click={() => steps[step++]()}>next</button>
