<script>
	let a = 1;
	let b = 0;
	let p = 0;
	$: {
		console.log('s0', b);
		p = (b + 0) % 2;
	}
	$: {
		console.log('s1');
	}
	const steps = [
		() => { a = 3; b = 5; },
		() => { b = 3; a = 4; },
		() => { b = 5; b = 0; },
	];
	let step = 0;
</script>

<output>a={a} b={b} p={p}</output>
<button on:click={() => steps[step++]()}>next</button>
