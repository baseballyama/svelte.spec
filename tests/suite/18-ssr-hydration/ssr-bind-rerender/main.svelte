<script>
	import Child from './Child.svelte';
	let value = $state();
</script>

<p>before: {value}</p>
<Child bind:value />
<p>after: {value}</p>
