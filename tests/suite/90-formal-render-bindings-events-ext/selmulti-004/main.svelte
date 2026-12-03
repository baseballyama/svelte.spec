<script>
	let value = $state(null);
	const steps = [
		() => { value = ["a","c"]; },
		() => { value = ["b","c","z"]; },
		() => { value = ["b","c"]; },
	];
	let step = 0;
</script>

<select multiple bind:value><option value="a">a</option><option value="b" selected>b</option><option value="c">c</option></select>
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
