<script>
	import Child from './Child.svelte';
</script>

<Child><p slot="x" let:a>{@const a = 1}{a}</p></Child>
