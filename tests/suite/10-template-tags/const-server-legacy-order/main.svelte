<script>
	function log(v) {
		console.log(v);
		return v;
	}
</script>

{#if true}
	{@const a = log('a' + b)}
	{@const b = log('b')}
	<p>{a}</p>
{/if}
