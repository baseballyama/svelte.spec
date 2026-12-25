<script module>
	const b = 'module';
</script>

{#snippet row(outer, b, w = b)}
	<i>{outer}</i><i>{b}</i><i>{w}</i>
	{#if true}<i>{b}</i>{/if}
{/snippet}
{@render row(b, 'argument')}
<i>{b}</i>
