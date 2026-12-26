<script>
	let a = $state(0);
	let b = $state(0);
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { b = 1; b = 0; },
		() => { a = 1; },
		() => { b = 1; b = 0; },
		() => { a = 0; },
	];
	let step = 0;
</script>

<output>{#if check('t0', a)}<b>branch 0</b>{:else if check('t1', b)}<b>branch 1</b>{:else}<i>else</i>{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
