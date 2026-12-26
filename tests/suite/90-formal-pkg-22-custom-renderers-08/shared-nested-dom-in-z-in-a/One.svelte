<svelte:options customRenderer="./z.js" />
<script>
	import Three from './Three.svelte';
	import Two from './Two.svelte';
	import { state } from './state.svelte.js';
	let { i } = $props();
</script>
{i}<Two {i} />{#if state.b}<Three {i} />{/if}
