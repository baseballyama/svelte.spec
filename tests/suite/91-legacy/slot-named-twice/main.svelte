<script>
	import Child from './Child.svelte';
	let n = 0;
</script>

<Child><button slot="a" on:click={() => n++}>{n}</button></Child>
