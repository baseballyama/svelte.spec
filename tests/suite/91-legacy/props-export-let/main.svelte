<script>
	import Child from './Child.svelte';
	let name = 'a';
</script>

<Child {name} />
<Child name="b" greeting="Hi" />
<button on:click={() => (name = 'c')}>x</button>
