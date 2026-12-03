<script>
	/* svelte-ignore a11y_autofocus */
	let count = 0;
	function inc() {
		count++;
	}
</script>

<button onclick={inc}>{count}</button>
