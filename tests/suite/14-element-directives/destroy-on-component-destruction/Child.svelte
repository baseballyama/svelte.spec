<script>
	let { label } = $props();
	function a(node) {
		console.log('action', label, node.isConnected);
		return { destroy: () => console.log('destroy', label) };
	}
	function att(node) {
		console.log('attach', label);
		return () => console.log('cleanup', label);
	}
</script>

<p use:a {@attach att}>{label}</p>
