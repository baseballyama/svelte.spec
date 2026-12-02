<svelte:options runes={false} />

<script>
	export let text = 'one';
	let show = true;
	function tip(node, value) {
		console.log('called', node.nodeName, value, node.isConnected);
		return {
			update: (v) => console.log('update', v),
			destroy: () => console.log('destroy', node.isConnected)
		};
	}
	function plain(node) {
		console.log('plain', arguments.length);
	}
</script>

<button on:click={() => (text = 'two')}>change</button>
<button on:click={() => (show = false)}>hide</button>
{#if show}
	<div use:tip={text} use:plain></div>
{/if}
