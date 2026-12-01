<script>
	import Child from './Child.svelte';
	let n = 'a';
</script>

<Child><p slot={n}>x</p></Child>
