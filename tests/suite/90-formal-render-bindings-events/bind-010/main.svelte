<script>
	let value = $state("x");
	const steps = [
		() => { value = true; },
	];
	let step = 0;
</script>

<input type="checkbox" bind:checked={value} />
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
