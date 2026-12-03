<svelte:options runes />
<script>
	import C from "./C.svelte";
	let c = $state(1);
</script>

<C a=b{c} />
