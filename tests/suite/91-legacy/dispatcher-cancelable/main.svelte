<script>
	import Child from './Child.svelte';
</script>

<Child on:a={(e) => e.preventDefault()} on:b={(e) => e.preventDefault()} />
