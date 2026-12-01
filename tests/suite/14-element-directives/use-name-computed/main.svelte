<script>
	const lib = {
		'my-action': (node) => (node.textContent = 'dashed'),
		'2d': (node) => (node.title = 'digit')
	};
</script>

<p use:lib.my-action></p>
<p use:lib.2d></p>
