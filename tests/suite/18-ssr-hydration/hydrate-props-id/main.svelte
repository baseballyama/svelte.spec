<script>
	import Child from './Child.svelte';
	const id = $props.id();
	(globalThis.__ssr18_ids ??= []).push(id);
</script>

<p id={id}>{id}</p>
<Child />
<Child>
	<Child />
</Child>
