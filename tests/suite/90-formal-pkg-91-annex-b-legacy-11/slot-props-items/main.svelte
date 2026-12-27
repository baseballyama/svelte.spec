<script>
	import Child from './Child.svelte';
	import Counter from './Counter.svelte';
</script>

<Child let:x><Counter label={x} /></Child>
