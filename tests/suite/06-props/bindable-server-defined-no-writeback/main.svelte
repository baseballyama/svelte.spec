<script>
	import Child from './Child.svelte';

	let value = $state('from parent');
</script>

<span>{value}</span>
<Child bind:value />
<span>{value}</span>
