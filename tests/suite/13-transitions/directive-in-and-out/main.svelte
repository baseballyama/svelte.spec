<script>
	function f() {
		return {};
	}
	let items = $state([1, 2]);
</script>

<div in:f out:f></div>
<div out:f|global in:f={{}}></div>
