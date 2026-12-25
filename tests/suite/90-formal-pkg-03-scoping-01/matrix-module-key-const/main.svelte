<script module>
	const b = 'module';
</script>

<i>{b}</i>
{#key b}
	{@const b = 'inner'}
	<p title={b}>{b}</p>
{/key}
<i>{b}</i>
