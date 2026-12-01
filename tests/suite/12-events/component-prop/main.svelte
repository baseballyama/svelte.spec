<script>
	import Child from './Child.svelte';
</script>

<Child onclick={() => console.log('should not run')} onlabel="text" />
