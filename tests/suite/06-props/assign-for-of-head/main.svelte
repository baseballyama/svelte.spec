<script>
	let { a = 1 } = $props();
	function run() {
		for (a of [2, 3]);
	}
</script>

<button onclick={run}>{a}</button>
