<script>
	let count = 0;
	// svelte-ignore a11y_autofocus
	function inc() {
		count++;
	}
</script>

<button onclick={inc}>{count}</button>
