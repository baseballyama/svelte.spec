<svelte:options immutable />

<script>
	import Child from './Child.svelte';
	let o = { n: 1 };
</script>

<Child {o} />
<button on:click={() => (o.n += 1)}>mutate</button>
<button on:click={() => (o = { ...o })}>copy</button>
