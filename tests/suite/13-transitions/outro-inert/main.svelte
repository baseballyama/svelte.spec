<script>
	let visible = $state(true);

	function t(node) {
		return { duration: 100 };
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p transition:t></p>
	<span in:t></span>
{/if}
