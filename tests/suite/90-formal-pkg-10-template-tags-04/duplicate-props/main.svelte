<script>
	import Child from './Child.svelte';
</script>

<Child>{#snippet a()}1{/snippet}{#snippet a()}1{/snippet}</Child>
