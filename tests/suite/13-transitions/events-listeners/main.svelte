<script>
	let visible = $state(false);

	function t(node) {
		for (const type of ['introstart', 'introend', 'outrostart', 'outroend']) {
			node.addEventListener(type, () => console.log(type));
		}
		return { delay: 10, duration: 100 };
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p transition:t></p>
{/if}
