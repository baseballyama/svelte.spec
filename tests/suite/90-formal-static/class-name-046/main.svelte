<script>
	let C = 1;
	function make() {
		let $C = 1;
		return [class $C {}, $C];
	}
</script>

<p>{typeof make}</p>
