<script>
	function attachment(node) {
		console.log(arguments.length, this, node.isConnected, node.id, [...node.classList].join(' '), node.style.color, node.innerHTML);
	}
</script>

<section>
	<div id="x" class:big={true} style:color="red" {@attach attachment}><b>content</b></div>
</section>
