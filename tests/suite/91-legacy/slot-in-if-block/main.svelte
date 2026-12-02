<script>
	import Box from './Box.svelte';
	let n = 0;
</script>

<Box><span>{n}</span></Box>
<button on:click={() => n++}>inc</button>
