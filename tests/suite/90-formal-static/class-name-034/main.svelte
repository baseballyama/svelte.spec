<script>
	let foo = 1;
	function make() {
		return class $foo {};
	}
</script>

<p>{typeof make}</p>
