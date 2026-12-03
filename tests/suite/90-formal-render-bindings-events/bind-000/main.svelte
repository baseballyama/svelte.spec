<script>
	let value = $state(5);
	const steps = [
		() => { value = ""; },
		() => { value = 0; },
		() => { value = null; },
	];
	let step = 0;
</script>

<input bind:value />
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
