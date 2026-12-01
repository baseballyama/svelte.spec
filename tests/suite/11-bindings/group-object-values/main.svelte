<script>
	const options = [{ id: 1 }, { id: 2 }];
	let one = $state(options[1]);
	let many = $state([]);
</script>

{#each options as option}
	<input type="radio" bind:group={one} value={option} />
	<input type="checkbox" bind:group={many} value={option} />
{/each}
<output>{one.id} {many === undefined ? '' : many.map((o) => (o === options[0] ? 'first' : 'second')).join(',')}</output>
