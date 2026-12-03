<script>
	let count = 0;
	// svelte-ignore non_reactive_update
	function inc() {
		count++;
	}
</script>

<button onclick={inc}>{count}</button>
