<script>
	let { children } = $props();
	const id = $props.id();
	(globalThis.__ssr18_ids ??= []).push(id);
</script>

<span id={id}>{id}</span>
{@render children?.()}
