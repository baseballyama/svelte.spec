<!-- svelte-ignore-next non_reactive_update -->
<script>
	let count = 0;
	function inc() {
		count++;
	}
</script>

<button onclick={inc}>{count}</button>
