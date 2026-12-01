<script>
	let show = $state(true);

	function t(node, params, { direction }) {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

<button onclick={() => (show = !show)}>toggle</button>

{#if show}
	<p transition:t></p>
	{#if true}
		<span transition:t|global></span>
		<i transition:t></i>
	{/if}
{/if}
