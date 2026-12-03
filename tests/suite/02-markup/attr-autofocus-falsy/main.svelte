<script>
	let { f = false } = $props();
</script>

<!-- svelte-ignore a11y_autofocus -->
<input autofocus={f} />
<!-- svelte-ignore a11y_autofocus -->
<input autofocus={0} />
