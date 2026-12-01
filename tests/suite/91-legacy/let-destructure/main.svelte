<script>
	import Child from './Child.svelte';
</script>

<Child let:item={{ a, b: [x, y] }}>{a}{x}{y}</Child>
