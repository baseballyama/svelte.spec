<script>
	const b = 'instance';
</script>

{#each ['inner'] as b}{#snippet r(y)}<i>{y}</i>{/snippet}{@render r(b)}{/each}
<i>{b}</i>
