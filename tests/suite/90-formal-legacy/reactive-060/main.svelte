<script>
	let a = 1;
	let b = 2;
	let p = 0;
	$: {
		console.log('s0', p);
	}
	$: {
		console.log('s1', b);
		p = (b + 3) % 4;
	}
	const steps = [
		() => { a = 1; b = 1; },
		() => { a = 0; a = 1; },
		() => { a = 0; },
		() => { b = 4; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p}</output>
<button on:click={() => steps[step++]()}>next</button>
