<script>
	function f() {}
	let p = Promise.resolve(1);
</script>

<div transition:f={{ x: await p }}></div>
