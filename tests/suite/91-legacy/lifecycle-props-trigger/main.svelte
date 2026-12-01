<script>
	import Child from './Child.svelte';
	let value = 1;
</script>

<Child {value} />
<button on:click={() => value++}>x</button>
