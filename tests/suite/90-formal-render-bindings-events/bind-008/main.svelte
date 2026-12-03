<script>
	let value = $state(null);
	const steps = [
		() => { value = null; },
		() => { value = 7; },
		() => { value = "a"; },
		() => { value = "a"; },
	];
	let step = 0;
</script>

<input bind:value />
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
