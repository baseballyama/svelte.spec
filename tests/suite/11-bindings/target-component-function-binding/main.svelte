<script>
	import Child from "./Child.svelte";
	let v = $state();
</script>

<Child bind:value={() => v, (x) => (v = x)} />
