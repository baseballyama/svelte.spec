<script>
	let value = $state(2);
	const values = ["b",2];
	const steps = [
		() => { value = 2; },
		() => { value = 2; },
	];
	let step = 0;
</script>

{#each values as v}<input type="radio" bind:group={value} value={v} />{/each}
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
