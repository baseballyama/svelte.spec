<script>
	let value = $state(["a"]);
	const steps = [
		() => { value = ["z"]; },
		() => { value = undefined; },
	];
	let step = 0;
</script>

<select multiple bind:value><option value="a">a</option><option value="b" selected>b</option></select>
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
