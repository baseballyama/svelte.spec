<script>
	import C from './C.svelte';
</script>

<C let:x>
	<input bind:value={x} />
</C>
