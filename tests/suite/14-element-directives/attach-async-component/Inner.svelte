<script>
	function renderContent(node) {
		node.textContent = 'foo';
		console.log('attach');
		return () => console.log('cleanup', node.isConnected);
	}
	const test = await Promise.resolve('foo');
</script>

<p>{test}</p>
<div {@attach renderContent}></div>
