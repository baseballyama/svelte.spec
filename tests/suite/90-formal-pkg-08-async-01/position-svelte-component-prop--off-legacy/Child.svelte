<script>
	let { x = $bindable(), children, ...rest } = $props();
</script>

<p>{typeof x} {Object.keys(rest).length}</p>
{@render children?.()}
