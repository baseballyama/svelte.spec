<script>
	import Child from './Child.svelte';
	let obj = { n: 0 };
</script>

<Child {obj} />
<button on:click={() => { obj.n += 1; }}>mutate</button>
<button on:click={() => { obj = { ...obj }; }}>copy</button>
