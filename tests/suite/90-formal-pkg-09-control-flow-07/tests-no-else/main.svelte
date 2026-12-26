<script>
	let a = $state(0);
	let b = $state(0);
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { b = 1; },
		() => { b = 2; },
		() => { a = 1; },
		() => { a = 0; b = 0; },
	];
	let step = 0;
</script>

<output>{#if check('t0', a)}<b>branch 0</b>{:else if check('t1', (b > 1))}<b>branch 1</b>{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
