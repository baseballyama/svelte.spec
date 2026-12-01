<script>
	import Child from './Child.svelte';
	const p = Promise.resolve(() => {});
</script>

<Child {@attach await p} />
