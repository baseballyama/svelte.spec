<script>
	let { a = 'none' } = $props();
	function run() {
		for (a in { x: 1, y: 2 });
	}
</script>

<button onclick={run}>{a}</button>
