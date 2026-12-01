<script>
	import Box from './Box.svelte';
	let n = 0;
</script>

<Box><button on:click={() => n++}>{n}</button></Box>
