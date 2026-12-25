<script>
	let { title, children } = $props();
</script>

<p {title}>{@render children()}</p>
