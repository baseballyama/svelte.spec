<script>
	let outer = $state(false);

	function t(node) {
		console.log(node.className);
		return {};
	}
</script>

<button onclick={() => (outer = !outer)}>outer</button>

{#if outer}
	{#if true}
		<p class="unknown" in:t|unknown></p>
		<p class="both" in:t|local|global></p>
	{/if}
{/if}
