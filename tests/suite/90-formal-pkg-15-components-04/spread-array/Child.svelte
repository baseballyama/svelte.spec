<script>
	let props = $props();
	const show = (v) => (v === undefined ? '"undefined"' : typeof v === 'object' && v !== null ? '"[object]"' : JSON.stringify(v));
	console.log('init');
</script>

<p>{JSON.stringify(Object.keys(props))}</p>
<p>{show(props[0])}</p>
<p>{show(props[2])}</p>
