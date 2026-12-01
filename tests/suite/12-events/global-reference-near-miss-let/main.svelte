<script>
	import C from './C.svelte';
</script>

<C let:onclick>
	<button {onclick}>let</button>
</C>
