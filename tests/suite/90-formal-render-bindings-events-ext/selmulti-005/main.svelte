<script>
	let value = $state(undefined);
	const steps = [
		() => { value = ["b"]; },
		() => { value = ["a","b","z"]; },
		() => { value = ["b"]; },
	];
	let step = 0;
</script>

<select multiple bind:value><option value="a" selected>a</option><option value="b" selected>b</option></select>
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
