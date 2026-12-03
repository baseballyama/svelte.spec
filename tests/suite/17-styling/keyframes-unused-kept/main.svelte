<script>
	import Child from './Child.svelte';
</script>

<Child />

<style>
	@keyframes k { from { opacity: 0; } to { opacity: 1; } }
	:global(.child) { animation-name: k; }
</style>
