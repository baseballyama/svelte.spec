<script>
	import Child from './Child.svelte';
</script>

<Child><p>1</p></Child>

<style>
	:is(:global(div)) > p { color: red; }
	div > p { background-color: red; }
</style>
