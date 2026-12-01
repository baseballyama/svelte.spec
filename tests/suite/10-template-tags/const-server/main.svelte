<script>
	function log(v) {
		console.log(v);
		return v;
	}
</script>

{#if true}
	{@const a = log('a')}
	{@const b = log('b')}
	<p>{a}{b}{a}</p>
{/if}
