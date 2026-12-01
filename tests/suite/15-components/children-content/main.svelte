<script>
	import Box from './Box.svelte';
	let count = $state(0);
</script>

<Box><b>{count}</b></Box>
<Box />
<button onclick={() => count++}>inc</button>
