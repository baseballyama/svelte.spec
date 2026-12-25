<script>
	import Child from './Child.svelte';
</script>

<Child let:a>{@const a = 1}{a}</Child>
