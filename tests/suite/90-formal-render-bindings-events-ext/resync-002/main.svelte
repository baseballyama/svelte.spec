<script>
	let value = $state("a");
	// the setter of the function binding upper-cases the value
	const set = (v) => { value = typeof v === 'string' ? v.toUpperCase() : v; };
	const steps = [
		() => { value = "a"; },
	];
	let step = 0;
</script>

<input bind:value={() => value, set} />
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value)}</output>
