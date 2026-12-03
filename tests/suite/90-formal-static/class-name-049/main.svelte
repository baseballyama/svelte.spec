<script>
	let foo = 1;
	function make() {
		let $foo = 1;
		return [class $foo {}, $foo];
	}
</script>

<p>{typeof make}</p>
