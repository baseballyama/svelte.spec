<script>
	let value = $state("kept");
	// the setter of the function binding rejects the value
	const set = () => {};
	const steps = [
		() => { value = "Q"; },
		() => { value = "ABC"; },
		() => { value = "zz"; },
	];
	let step = 0;
</script>

<input bind:value={() => value, set} />
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value)}</output>
