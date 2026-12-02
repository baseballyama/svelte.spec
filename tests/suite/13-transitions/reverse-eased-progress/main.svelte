<script>
	let visible = $state(false);

	function t(node) {
		return { duration: 100, easing: (p) => p * p, tick: (t) => (node.dataset.t = String(t)) };
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p transition:t></p>
{/if}
