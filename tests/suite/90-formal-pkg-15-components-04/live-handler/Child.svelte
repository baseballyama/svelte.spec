<script>
	let props = $props();
	const show = (v) => (v === undefined ? '"undefined"' : typeof v === 'object' && v !== null ? '"[object]"' : JSON.stringify(v));
	console.log('init');
	const reads = [() => show(props.a), () => show(props.a)];
</script>


<button onclick={() => console.log(JSON.parse(reads.shift()()))}>read</button>
