<script>
	const b = 'instance';
</script>

{#each ['inner'] as b}{#if b === 'inner'}<i>yes</i>{:else}<i>no</i>{/if}{/each}
<i>{b}</i>
