<script>
	let props = $props();
	const describe = (v) => (typeof v === 'string' ? JSON.stringify(v) : `${typeof v}:${String(v)}`);
</script>

{#each Object.keys(props) as key}<p>{key}={describe(props[key])}</p>{/each}
