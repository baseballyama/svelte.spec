<script>
	import Child from './Child.svelte';
	const existing = typeof document !== 'undefined' ? document.querySelector('main p') : null;
	function att(node) {
		console.log('same node', node === existing, node.textContent);
	}
</script>

<Child {@attach att} />
