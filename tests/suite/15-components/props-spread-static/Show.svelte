<script>
	let props = $props();
	const describe = (v) => (typeof v === 'string' ? v : `${typeof v}:${String(v)}`);
</script>

<p>{#each Object.keys(props) as key}[{key}={describe(props[key])}]{/each}</p>
