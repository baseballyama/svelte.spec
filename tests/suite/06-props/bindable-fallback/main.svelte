<script>
	import Child from './Child.svelte';

	let value = $state('bound');
</script>

<Child />
<Child value={undefined} />
<Child bind:value />
