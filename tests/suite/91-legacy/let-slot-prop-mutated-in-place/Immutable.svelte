<svelte:options runes={false} immutable />
<script>
	import Child from './Child.svelte';
</script>

<Child let:o={{ a }} let:o={same}><p>{a} {same.a}</p></Child>
