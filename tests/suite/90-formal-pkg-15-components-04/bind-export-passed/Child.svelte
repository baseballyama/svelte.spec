<script>
	let props = $props();
	const show = (v) => (v === undefined ? '"undefined"' : typeof v === 'object' && v !== null ? '"[object]"' : JSON.stringify(v));
	console.log('init');
	export const value = 'exported';
</script>

<p>{JSON.stringify(Object.keys(props))}</p>
<p>{show(props.value)}</p>
