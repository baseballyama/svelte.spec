<script>
	import Child from './Child.svelte';

	let value = $state();
</script>

<Child bind:value />
<p>{String(value)}</p>
