<script>
	import Box from './Box.svelte';
	const extra = { header: 'from spread' };
</script>

<Box {...extra}>
	{#snippet header()}a{/snippet}
</Box>
<Box other="x">
	{#snippet header()}a{/snippet}
</Box>
