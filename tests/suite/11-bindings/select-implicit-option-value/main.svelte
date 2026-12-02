<script>
	let values = [1, 2, 3];
	let foo = $state(2);
</script>

<select bind:value={foo}>
	{#each values as v}
		<option>{v}</option>
	{/each}
</select>
<p>foo: {typeof foo} {foo}</p>
