<script>
	let props = $props();
	const show = (v) => (v === undefined ? '"undefined"' : typeof v === 'object' && v !== null ? '"[object]"' : JSON.stringify(v));
	console.log('init');
	const reads = [() => show(props.b), () => show(props.a)];
</script>

<p>{show(props.c)}</p>
<p>{show(props.b)}</p>
<p>{show(props.x)}</p>
<button onclick={() => console.log(JSON.parse(reads.shift()()))}>read</button>
