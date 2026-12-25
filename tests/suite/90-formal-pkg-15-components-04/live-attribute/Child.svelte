<script>
	let props = $props();
	const show = (v) => (v === undefined ? '"undefined"' : typeof v === 'object' && v !== null ? '"[object]"' : JSON.stringify(v));
	console.log('init');
</script>

<p>{show(props.a)}</p>
<p>{show(props.b)}</p>
<p>{show(props.c)}</p>
<p>{show(props.d)}</p>
<p>{show(props.e)}</p>
