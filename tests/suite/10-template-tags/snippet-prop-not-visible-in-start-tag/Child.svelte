<script>
	let { title, header } = $props();
</script>

<p title={typeof title}>{@render header()}</p>
