<script>
	let value = $state(1);
	const values = [1,"b"];
	const steps = [
		() => { value = "zz"; },
	];
	let step = 0;
</script>

<select bind:value>{#each values as v}<option value={v}>{v}</option>{/each}</select>
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
