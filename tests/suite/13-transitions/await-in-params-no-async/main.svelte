<script>
	function f() {}
	let p = Promise.resolve(1);
</script>

<div in:f={await p}></div>
