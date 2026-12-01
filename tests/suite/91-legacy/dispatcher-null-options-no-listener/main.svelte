<script>
	import Child from './Child.svelte';
</script>

<Child on:other={() => console.log('other')} />
