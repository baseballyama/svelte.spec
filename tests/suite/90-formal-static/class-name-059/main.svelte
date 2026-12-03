<script>
	let r = $state(0);
	function make() {
		let $state = 1;
		return [class $state {}, $state];
	}
</script>

<p>{typeof make}</p>
