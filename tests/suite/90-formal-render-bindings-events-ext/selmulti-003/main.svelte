<script>
	let value = $state(["z"]);
	const steps = [
		() => { value = ["d"]; },
		() => { value = null; },
	];
	let step = 0;
</script>

<select multiple bind:value><option value="a">a</option><option value="b">b</option><option value="c" selected>c</option><option value="d" selected>d</option></select>
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
