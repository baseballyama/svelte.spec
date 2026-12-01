<script>
	let visible = $state(false);

	function t(node, params) {
		console.log(`${node.id} ${JSON.stringify(params)} ${Object.getPrototypeOf(params) === Object.prototype}`);
		return {};
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p id="none" in:t></p>
	<p id="undefined" in:t={undefined}></p>
	<p id="null" in:t={null}></p>
	<p id="zero" in:t={0}></p>
{/if}
