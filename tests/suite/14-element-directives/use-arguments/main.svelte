<script>
	let count = $state(0);
	function a(node, value) {
		console.log(node.nodeName, arguments.length, value, this);
	}
</script>

<button onclick={() => count++}>{count}</button>
<div use:a></div>
<span use:a={count}></span>
<em use:a={undefined}></em>
