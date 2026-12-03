<script>
	let value = $state("kept");
	// the setter of the function binding keeps the value
	const set = (v) => { value = v; };
	const steps = [
		() => { value = "Q"; },
	];
	let step = 0;
</script>

<input bind:value={() => value, set} />
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value)}</output>
