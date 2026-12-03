<script>
	let name = $state('world');
	function a(node) {
		console.log(node.isConnected, node.parentNode?.nodeName, node.id, [...node.classList].join(' '), node.style.color, node.innerHTML);
	}
</script>

<section>
	<div use:a id={name} class:big={true} style:color="red"><b>hello {name}</b></div>
</section>
