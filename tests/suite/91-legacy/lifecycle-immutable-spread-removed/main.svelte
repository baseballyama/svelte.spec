<svelte:options runes={false} />
<script>
	import Child from './Child.svelte';
	let o = { p: 1 };
</script>

<Child {...o} />
<button on:click={() => (o = { p: 2 })}>change</button>
<button on:click={() => (o = {})}>remove</button>
