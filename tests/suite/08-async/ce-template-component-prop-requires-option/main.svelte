<script>
	import Child from './Child.svelte';
</script>

<Child value={await Promise.resolve(1)} />
