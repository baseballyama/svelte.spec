<script>
	import Child from './Child.svelte';
	let n = 1;
</script>

<Child><p slot={n}>x</p></Child>
