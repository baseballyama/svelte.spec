<script>
	let r = $state(0);
	function make() {
		let $$foo = 1;
		return [class $$foo {}, $$foo];
	}
</script>

<p>{typeof make}</p>
