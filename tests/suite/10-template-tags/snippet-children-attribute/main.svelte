<script>
	import Child from './Child.svelte';
</script>

{#snippet attr()}from attribute{/snippet}

<Child children={attr}>from content</Child>
