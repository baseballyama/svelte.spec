<script>
	let n = $state(1);

	function get_n() {
		return n;
	}

	let { value = get_n() * 10 } = $props();
</script>

<button onclick={() => n++}>{value}</button>
