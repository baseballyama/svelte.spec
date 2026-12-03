<script>
	let props = $props();
</script>

<p>{Object.keys(props).join(',')}</p>
{@render props.children?.()}
