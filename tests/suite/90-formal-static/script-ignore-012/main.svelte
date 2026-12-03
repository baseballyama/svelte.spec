<script>
	/* svelte-ignore non_reactive_update */
	let count = 0;
	function inc() {
		count++;
	}
</script>

<button onclick={inc}>{count}</button>
