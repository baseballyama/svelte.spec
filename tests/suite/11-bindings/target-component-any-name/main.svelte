<script>
	import Child from "./Child.svelte";
	let v = $state();
</script>

<Child bind:anything={v} bind:group={v} bind:value|mod={v} />
