<script>
	function a(node, value) {
		console.log('param', value);
	}
	function side(v) {
		console.log('side', v);
		return v;
	}
</script>

<div use:a={side(1), side(2)}></div>
