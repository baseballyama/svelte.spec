<script module>
	const b = 'module';
</script>

{#snippet row()}
	{@const b = 'inner'}
	<i>{b}</i>
{/snippet}
{@render row()}
<i>{b}</i>
