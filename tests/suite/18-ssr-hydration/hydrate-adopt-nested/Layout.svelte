<script>
	let { children } = $props();
</script>

<p>This <code>p</code> and the children below are direct children of the root.</p>
{@render children()}
