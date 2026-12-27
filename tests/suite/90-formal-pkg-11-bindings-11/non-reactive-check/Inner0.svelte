<script>
	let { o = $bindable() } = $props();
</script>

<input bind:value={o.a} />
