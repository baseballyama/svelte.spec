<script>
	let show = false;
</script>

<p>static</p>
{#if show}
	<p>{await Promise.resolve('hidden')}</p>
{/if}
