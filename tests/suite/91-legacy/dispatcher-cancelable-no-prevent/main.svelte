<script>
	import Child from './Child.svelte';
</script>

<Child on:a={() => {}} on:b={(e) => e.preventDefault()} />
