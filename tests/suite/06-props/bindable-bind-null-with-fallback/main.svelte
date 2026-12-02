<script>
	import Child from './Child.svelte';

	let value = $state(null);
</script>

<Child bind:value />
<p>{String(value)}</p>
