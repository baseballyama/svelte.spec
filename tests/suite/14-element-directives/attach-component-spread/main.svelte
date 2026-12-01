<script>
	import Button from './Button.svelte';
	import Rest from './Rest.svelte';
	let show = $state(true);
	function attachment(node) {
		console.log('attach', node.nodeName, node.className);
		return () => console.log('cleanup', node.nodeName);
	}
</script>

<button onclick={() => (show = false)}>hide</button>
{#if show}
	<Button {@attach attachment}>a</Button>
	<Rest label="x" {@attach attachment} />
{/if}
