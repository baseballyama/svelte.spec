<script>
	let count = $state(0);
	let param = $state(0);
	function a(node, value) {
		console.log('called', count, value);
	}
</script>

<button onclick={() => { count++; param++; }}>inc</button>
<div use:a={param}></div>
