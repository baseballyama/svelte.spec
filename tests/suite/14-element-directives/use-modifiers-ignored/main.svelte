<script>
	function a(node, value) {
		console.log('a', node.nodeName, value);
	}
</script>

<div use:a|foo|bar={1}></div>
<p use:a|></p>
