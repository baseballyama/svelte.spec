<script>
	let value = $state(0);
	const steps = [
		() => { value = null; },
		() => { value = 42; },
		() => { value = 3; },
	];
	let step = 0;
</script>

<input type="number" bind:value />
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
