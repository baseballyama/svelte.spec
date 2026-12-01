<script>
	import Box from './Box.svelte';
	let header = $state();
</script>

<Box bind:header>
	{#snippet header()}a{/snippet}
</Box>
