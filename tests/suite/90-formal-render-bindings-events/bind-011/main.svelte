<script>
	let value = $state(1);
	const steps = [
		() => { value = 0; },
		() => { value = 0; },
	];
	let step = 0;
</script>

<details bind:open={value}><summary>s</summary>d</details>
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
