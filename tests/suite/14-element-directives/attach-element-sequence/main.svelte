<script>
	function side() {
		console.log('side');
	}
	const a = (node) => console.log('attached', node.nodeName);
</script>

<div {@attach side(), a}></div>
