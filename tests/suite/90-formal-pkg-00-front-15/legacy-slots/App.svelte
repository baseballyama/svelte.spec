<script>
	import Box from './Box.svelte';

	let s = 's';
</script>

<Box n={1} let:item>default {item}{s}<svelte:fragment slot="top" let:up><b>{up}{s}</b></svelte:fragment></Box><Box></Box>
