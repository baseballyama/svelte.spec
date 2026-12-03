<script>
	let r = $state(0);
	function make() {
		let $C = 1;
		return [class $C {}, $C];
	}
</script>

<p>{typeof make}</p>
