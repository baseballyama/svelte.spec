<script>
	let { visible = true, foo = 1 } = $props();
	let state = $state({ visible, foo });

	function bar(node, params, { direction }) {
		console.log(`${direction} ${params}`);
		return {};
	}
</script>

<button onclick={() => { state.foo = 2; state.visible = false; }}>hide</button>
<button onclick={() => { state.foo = 3; state.visible = true; }}>show</button>

{#if state.visible}
	<div transition:bar={state.foo}></div>
{/if}
