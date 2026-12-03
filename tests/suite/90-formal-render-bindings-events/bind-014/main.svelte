<script>
	let value = $state(["c"]);
	const values = [2,"c"];
	const steps = [
		() => { value = "x"; },
	];
	let step = 0;
</script>

{#each values as v}<input type="checkbox" bind:group={value} value={v} />{/each}
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
