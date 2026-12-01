<script>
	import Child from "./Child.svelte";
	let v = $state();
</script>

<Child bind:group={() => v, (x) => (v = x)} />
