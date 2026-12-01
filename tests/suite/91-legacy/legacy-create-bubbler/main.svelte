<script>
	import Child from './Child.svelte';
</script>

<Child on:click={(e) => console.log('bubbled', e.type)} />
