<script>
	let value = $state([2]);
	const values = [2,1,"b"];
	const steps = [
		() => { value = "ab1"; },
		() => { value = [2,1]; },
		() => { value = [2,1,"b"]; },
		() => { value = []; },
	];
	let step = 0;
</script>

{#each values as v}<input type="checkbox" bind:group={value} value={v} />{/each}
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
