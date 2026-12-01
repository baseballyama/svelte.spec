<script>
	import Child from './Child.svelte';
</script>

<Child on:click={(e) => console.log('parent', e.type, e.target.tagName)} />
