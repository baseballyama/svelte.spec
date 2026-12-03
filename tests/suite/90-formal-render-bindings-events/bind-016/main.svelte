<script>
	let value = $state("");
	const steps = [
		() => { value = 7; },
	];
	let step = 0;
</script>

<input bind:value />
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
