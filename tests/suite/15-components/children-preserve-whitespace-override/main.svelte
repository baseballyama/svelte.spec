<svelte:options preserveWhitespace={true} />

<script>
	import Box from './Box.svelte';
</script>

<Box> {#snippet children()}snippet{/snippet} </Box>
