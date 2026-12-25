<script>
	let visible = $state(true);

	function t(node) {
		return { duration: 100, easing: (p) => (p === 1 ? 1 : -p), tick: (t) => (node.dataset.t = t.toFixed(3)) };
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p transition:t></p>
{/if}
