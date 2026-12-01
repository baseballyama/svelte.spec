<script>
	import Child from './Child.svelte';
	let value = $state('bound');
	const props = { value: 'spread' };
</script>

<Child bind:value {...props} />
<Child {...props} bind:value />
