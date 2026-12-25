<script>
	let props = $props();
	const show = (v) => (v === undefined ? '"undefined"' : typeof v === 'object' && v !== null ? '"[object]"' : JSON.stringify(v));
	console.log('init');
</script>

<p>{JSON.stringify(Object.keys(props))}</p>
<p>{show(props.class)}</p>
<p>{show(props.style)}</p>
<p>{show(props["data-x"])}</p>
<p>{show(props.onclick)}</p>
