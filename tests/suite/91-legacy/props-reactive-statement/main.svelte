<script>
	import Child from './Child.svelte';
	let n = 1;
</script>

<Child {n} />
<button on:click={() => n++}>x</button>
