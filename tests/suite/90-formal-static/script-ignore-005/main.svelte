<!-- svelte-ignore a11y_autofocus -->
<script>
	let count = 0;
	function inc() {
		count++;
	}
</script>

<button onclick={inc}>{count}</button>
