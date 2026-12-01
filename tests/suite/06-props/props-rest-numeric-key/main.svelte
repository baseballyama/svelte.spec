<script>
	import Child from './Child.svelte';

	const p = { 1: 'one', y: 'y' };
</script>

<Child {...p} />
