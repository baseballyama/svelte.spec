<script>
	import Row from './Row.svelte';
	const items = await Promise.resolve([{ title: 'Call 123 today', important: false }]);
</script>

<ul>{#each items as item}<Row {item} />{/each}</ul>
