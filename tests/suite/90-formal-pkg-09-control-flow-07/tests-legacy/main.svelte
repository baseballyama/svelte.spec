<script>
	let a = 0;
	let b = 1;
	let c = 1;
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { b = 0; },
		() => { a = 1; },
		() => { a = 0; b = 2; },
		() => { b = 0; c = 0; },
	];
	let step = 0;
</script>

<output>{#if check('t0', a)}<b>branch 0</b>{:else if check('t1', b)}<b>branch 1</b>{:else if check('t2', c)}<b>branch 2</b>{:else}<i>else</i>{/if}</output>
<button on:click={() => steps[step++]()}>next</button>
