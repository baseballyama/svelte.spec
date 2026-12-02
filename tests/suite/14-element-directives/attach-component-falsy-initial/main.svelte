<script>
	import Child from './Child.svelte';
	function attachment(node) {
		console.log('up', node.nodeName);
		return () => console.log('down');
	}
	let enabled = $state(false);
</script>

<button onclick={() => (enabled = !enabled)}>toggle</button>
<Child {@attach enabled && attachment} />
