<script>
	import Child from './Child.svelte';
</script>

<Child />
<svelte:window onwheel={() => console.log('parent')} />
