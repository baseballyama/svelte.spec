<script>
	let state = 1;
	function make() {
		let $state = 1;
		return [class $state {}, $state];
	}
</script>

<p>{typeof make}</p>
