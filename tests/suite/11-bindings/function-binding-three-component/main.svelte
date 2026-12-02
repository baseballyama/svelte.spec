<script>
	import Child from './Child.svelte';
	let v = $state(1);
</script>

<Child bind:value={() => v, (x) => (v = x), 3} />
