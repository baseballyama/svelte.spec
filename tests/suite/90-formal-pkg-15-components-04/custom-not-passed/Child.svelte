<script>
	let props = $props();
	const show = (v) => (v === undefined ? '"undefined"' : typeof v === 'object' && v !== null ? '"[object]"' : JSON.stringify(v));
	console.log('init');
</script>

<p>{JSON.stringify(Object.keys(props))}</p>
<p>{show(props["--x"])}</p>
<p>{show(props["--y"])}</p>
<p>{show(props.a)}</p>
<p>{show(props["-b"])}</p>
<p>{"--x" in props}</p>
