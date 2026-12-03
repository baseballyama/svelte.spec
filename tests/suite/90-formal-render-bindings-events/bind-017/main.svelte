<script>
	let value = $state(12);
	const steps = [
		() => { value = 3; },
		() => { value = null; },
		() => { value = 0; },
	];
	let step = 0;
</script>

<input type="number" bind:value />
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
