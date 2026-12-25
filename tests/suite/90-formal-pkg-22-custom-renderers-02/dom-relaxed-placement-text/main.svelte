<svelte:options customRenderer={null} />
<script>
	import Child from './Child.svelte';
	let { f } = $props();
</script>
<table>text<tbody><tr>{f}</tr></tbody></table>
