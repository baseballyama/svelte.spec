<script>
	let rows = $state([{ id: 'a' }, { id: 'b' }]);
</script>

{#each rows as row}
	<select bind:value={row.id}>
		<option value="a">a</option>
		<option value="b">b</option>
	</select>
{/each}
<output>{rows.map((r) => r.id).join(',')}</output>
