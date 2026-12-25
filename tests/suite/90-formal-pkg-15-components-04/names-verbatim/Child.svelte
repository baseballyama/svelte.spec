<script>
	let props = $props();
	const show = (v) => (v === undefined ? '"undefined"' : typeof v === 'object' && v !== null ? '"[object]"' : JSON.stringify(v));
	console.log('init');
</script>

<p>{JSON.stringify(Object.keys(props))}</p>
<p>{show(props.class)}</p>
<p>{show(props.style)}</p>
<p>{show(props["data-x"])}</p>
<p>{show(props["aria-label"])}</p>
<p>{show(props.onclick)}</p>
<p>{show(props.ON)}</p>
<p>{show(props.myProp)}</p>
<p>{show(props.myprop)}</p>
<p>{show(props.MYPROP)}</p>
<p>{show(props["xml:lang"])}</p>
<p>{show(props["a.b"])}</p>
<p>{show(props["日本"])}</p>
<p>{show(props["-x"])}</p>
<p>{show(props.$)}</p>
<p>{show(props.default)}</p>
<p>{show(props.constructor)}</p>
<p>{show(props.CLASS)}</p>
<p>{"Class" in props}</p>
