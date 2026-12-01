<script>
	let show = $state(true);

	function t(node) {
		console.log('called');
		return { duration: 100 };
	}
</script>

<button onclick={() => (show = !show)}>toggle</button>

{#if show}
	<p in:t></p>
	{#if true}
		<span transition:t></span>
	{/if}
{/if}
