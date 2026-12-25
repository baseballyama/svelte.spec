<script>
	import Child from './Child.svelte';
	let v = 1;
</script>

<Child><button let:v onclick={() => (v = 2)}>a</button></Child>
