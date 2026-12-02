<script>
	import Child from './Child.svelte';
	let extra = { a: 1, b: 2 };
</script>

<Child {...extra} />
<button on:click={() => (extra = { a: 3, b: 4, c: 5 })}>x</button>
