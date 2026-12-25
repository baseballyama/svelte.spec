<script>
	import Child from './Child.svelte';
</script>

<Child><Child slot="x" let:a>{@const a = 1}{a}</Child></Child>
