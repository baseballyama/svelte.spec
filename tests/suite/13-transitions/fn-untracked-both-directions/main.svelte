<script>
	let visible = $state(false);

	function t(node, params, { direction }) {
		console.log(`${direction} ${$effect.tracking()}`);
		return {};
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<div transition:t>clicks</div>
{/if}
