<script>
	import C from "./C.svelte";
	let x = () => {};
</script>

<C onclick={x} />
<button on:click={x}>a</button>
