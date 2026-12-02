<script>
	let visible = $state(false);

	function t(node, params) {
		console.log(`${node.id} ${typeof params} ${String(params)}`);
		return {};
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p id="false" in:t={false}></p>
	<p id="empty" in:t={''}></p>
	<p id="nan" in:t={NaN}></p>
	<p id="string" in:t="{'x'}"></p>
{/if}
