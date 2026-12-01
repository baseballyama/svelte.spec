<svelte:options preserveWhitespace={true} />

<script>
	import Box from './Box.svelte';
</script>

<Box> {#snippet other()}a{/snippet} </Box><Box>{#snippet other()}b{/snippet}</Box>
