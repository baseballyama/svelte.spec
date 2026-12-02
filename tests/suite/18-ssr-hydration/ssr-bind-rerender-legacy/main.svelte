<script>
	import Child from './Child.svelte';
	let value;
</script>

<p>before: {value}</p>
<Child bind:value />
<p>after: {value}</p>
