<script>
	let { value = $bindable(), children, ...rest } = $props();
</script>

<p>{Object.keys(rest).length}</p>
{@render children?.()}
