<svelte:options customRenderer="./z.js" />
<script>
	import { state } from './state.svelte.js';
	let { i } = $props();
</script>
{i}<b>{state.s}</b>
