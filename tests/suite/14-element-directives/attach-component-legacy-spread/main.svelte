<script>
	import RestProps from './RestProps.svelte';
	import AllProps from './AllProps.svelte';
	let show = $state(true);
	function attachment(node) {
		console.log('attach', node.nodeName);
		return () => console.log('cleanup', node.nodeName);
	}
</script>

<button onclick={() => (show = false)}>hide</button>
{#if show}
	<RestProps label="x" {@attach attachment} />
	<AllProps {@attach attachment} />
{/if}
