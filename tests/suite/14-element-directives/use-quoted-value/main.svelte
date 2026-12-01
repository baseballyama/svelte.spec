<script>
	function a(node, value) {
		console.log(typeof value, value);
	}
	const n = 42;
</script>

<div use:a="{n}"></div>
<div use:a='{n}'></div>
<div use:a = {n}></div>
