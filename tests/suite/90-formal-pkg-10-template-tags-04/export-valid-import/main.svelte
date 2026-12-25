<script module>
	export { a };
</script>

<script>
	import Child from './Child.svelte';
</script>

{#snippet a()}<Child />{Math.max(1, 2)}{/snippet}
