<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import { s0, s1, s2 } from './stores.js';

	let show = false;
</script>

<button on:click={() => (show = true)}>show</button>
{#if show}<C0 /><C1 /><C2 />{/if}
<output>{$s0} {$s1} {$s2}</output>
