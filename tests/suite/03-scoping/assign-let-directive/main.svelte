<script>
	import C from './C.svelte';
</script>

<C let:x>
	<button on:click={() => (x = 2)}>x</button>
</C>
