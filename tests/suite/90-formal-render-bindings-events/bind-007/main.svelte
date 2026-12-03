<script>
	let value = $state("c");
	const values = ["b",1,"c"];
	const steps = [
		() => { value = 1; },
	];
	let step = 0;
</script>

<select bind:value>{#each values as v}<option value={v}>{v}</option>{/each}</select>
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
