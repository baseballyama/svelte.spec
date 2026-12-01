<script>
	let show = $state(true);

	function t(node) {
		console.log(node.className);
		return {};
	}
</script>

<button onclick={() => (show = !show)}>toggle</button>
<p class="top" in:t></p>
{#if show}
	<p class="local" in:t></p>
	<p class="global" in:t|global></p>
{/if}
