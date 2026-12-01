<script>
	import Child from './Child.svelte';
</script>

<Child a="x" b={2} data-c="y" {...{ 1: 'one' }} />
