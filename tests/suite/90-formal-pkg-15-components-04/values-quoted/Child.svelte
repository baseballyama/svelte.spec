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
<p>{show(props.f)}</p>
<p>{show(props.g)}</p>
<p>{show(props.h)}</p>
<p>{props.a === props.c}</p>
<p>{props.d === props.e}</p>
