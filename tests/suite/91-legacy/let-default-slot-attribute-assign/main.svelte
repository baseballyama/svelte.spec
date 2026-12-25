<script>
	import Child from './Child.svelte';
	let v = 1;
</script>

<Child let:v><button slot="default" on:click={() => (v = 2)}>x</button></Child>
