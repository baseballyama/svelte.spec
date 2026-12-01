<script>
	import Child from './Child.svelte';
</script>

<Child {@attach () => console.log('called')} />
