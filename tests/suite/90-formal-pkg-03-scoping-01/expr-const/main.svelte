<script>
	const b = 'instance';
</script>

{#each ['inner'] as b}{#if true}{@const y = b}<i>{y}</i>{/if}{/each}
<i>{b}</i>
