<script>
	let props = $props();
	const show = (v) => (v === undefined ? '"undefined"' : typeof v === 'object' && v !== null ? '"[object]"' : JSON.stringify(v));
	console.log('init');
	const reads = [() => show(props.a)];
</script>

<p>{JSON.stringify(Object.keys(props))}</p>
<p>{show(props.a)}</p>
<p>{show(props.b)}</p>
<button onclick={() => console.log(JSON.parse(reads.shift()()))}>read</button>
