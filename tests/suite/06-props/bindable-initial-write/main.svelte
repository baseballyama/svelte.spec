<script>
	import Child from './Child.svelte';

	let value = $state();
</script>

<span>{value}</span>
<Child bind:value />
<span>{value}</span>
