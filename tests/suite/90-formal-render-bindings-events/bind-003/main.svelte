<script>
	let value = $state(true);
	const steps = [
		() => { value = ""; },
	];
	let step = 0;
</script>

<details bind:open={value}><summary>s</summary>d</details>
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
