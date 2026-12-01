<script>
	let { c = one() } = $props();

	function one() {
		return 1;
	}
</script>

<button onclick={() => (c = 5)}>{c}</button>
