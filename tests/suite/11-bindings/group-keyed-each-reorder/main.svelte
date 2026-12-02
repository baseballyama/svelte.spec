<script>
	let flavours = $state(['Vanilla', 'Strawberry', 'Chocolate', 'Lemon']);
	let choices = $state([]);
	const sorted = $derived(flavours.toSorted((a, b) => choices.includes(b) - choices.includes(a)));
</script>

{#each sorted as flavour (flavour)}
	<label><input type="checkbox" bind:group={choices} value={flavour} />{flavour}</label>
{/each}
<output>{choices.join(',')}</output>
