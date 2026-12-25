<script>
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
{#each [[b, 'item']] as [outer, b]}
	<i>{outer}</i><i>{b}</i>
	{#if true}<i>{b}</i>{/if}
{:else}
	<i>{b}</i>
{/each}
<i>{b}</i>
