<script>
	let props = $props();
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
</script>

<p>{show(Object.keys(props))}</p>
<p>{show(props.children)}</p>
<p>{show("children" in props)}</p>
