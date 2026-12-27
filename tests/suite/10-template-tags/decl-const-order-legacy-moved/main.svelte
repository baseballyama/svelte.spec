<script>
	function log(v) {
		console.log(v);
		return v;
	}
</script>

{#if true}
	{@const a = log('a') + b}
	{let x = log('x')}
	{@const b = log('b')}
	<p>{a}{x}{b}</p>
{/if}
