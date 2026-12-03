<script>
	let value = $state(false);
	const steps = [
		() => { value = "y"; },
	];
	let step = 0;
</script>

<details bind:open={value}><summary>s</summary>d</details>
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
