<script>
	import Child from "./Child.svelte";
	let a;
</script>

<Child bind:v={a} />
<output>{a}</output>
<button on:click={() => (a = undefined)}>clear</button>
