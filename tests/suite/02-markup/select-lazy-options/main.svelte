<script>
	let value = 'bar';
	let options = {};

	function loadOptions() {
		options = { foo: 'Foo', bar: 'Bar', baz: 'Baz' };
	}
</script>

<select {value}>
	{#each Object.entries(options) as [key, label] (key)}
		<option value={key}>{label}</option>
	{/each}
</select>

<button on:click={loadOptions}>Load options</button>
