<script>
	let value = $state("zz");
	const values = ["c",2,"a"];
	const steps = [
		() => { value = "a"; },
		() => { value = 2; },
		() => { value = "c"; },
		() => { value = 2; },
		() => { value = "c"; },
	];
	let step = 0;
</script>

{#each values as v}<input type="radio" bind:group={value} value={v} />{/each}
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
