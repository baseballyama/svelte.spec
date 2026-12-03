<script>
	let state = 1;
	function make() {
		return class $state {};
	}
</script>

<p>{typeof make}</p>
