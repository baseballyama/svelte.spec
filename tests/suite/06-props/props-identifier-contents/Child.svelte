<script>
	let props = $props();
</script>

<p>{Object.keys(props).join(',')} {props.a}</p>
{@render props.children?.()}
