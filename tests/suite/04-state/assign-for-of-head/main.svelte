<script>
	let a = $state(1);
	function run() {
		for (a of [2, 3]);
	}
</script>

<button onclick={run}>{a}</button>
