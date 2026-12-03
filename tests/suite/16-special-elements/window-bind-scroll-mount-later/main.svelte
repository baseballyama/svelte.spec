<script>
	import './window-globals.js';
	import { spy_scroll } from './scroll-spy.js';
	import Child from './Child.svelte';
	let show = $state(false);
	let y = $state(99);
	$effect.pre(() => {
		return spy_scroll();
	});
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}<Child bind:y />{/if}
<output>{y}</output>
