<script>
	const b = 'instance';
</script>

{#each ['inner'] as b}{#each [b] as y}<i>{y}</i>{/each}{/each}
<i>{b}</i>
