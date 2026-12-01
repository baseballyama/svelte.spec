<script>
	import Box from './Box.svelte';
</script>

<Box>
	<!-- a comment -->
	{#snippet children()}a{/snippet}
	{#snippet other()}b{/snippet}
</Box>
