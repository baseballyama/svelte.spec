<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import { s0, s1, s2, s3 } from './stores.js';

	let show = false;
</script>

<button on:click={() => (show = true)}>show</button>
{#if show}<C0 /><C1 /><C2 /><C3 />{/if}
<output>{$s0} {$s1} {$s2} {$s3}</output>
