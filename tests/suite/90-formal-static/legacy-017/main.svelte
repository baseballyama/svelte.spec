<script>
	import Child from './Child.svelte';
	let n = 1;
</script>

<Child><div slot="a" let:x>{x}</div></Child>
