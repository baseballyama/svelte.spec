<script>
	const existing = typeof document !== 'undefined' ? document.querySelector('main p') : null;
	function a(node) {
		console.log('same node', node === existing);
	}
</script>

<p use:a>server</p>
