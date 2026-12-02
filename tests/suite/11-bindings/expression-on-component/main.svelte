<script>
	import Child from './Child.svelte';
	let a = $state(1);
</script>

<Child bind:value={a + 1} />
