<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import { s1, s2 } from './stores.js';

	let show = false;
</script>

<button on:click={() => (show = true)}>show</button>
{#if show}<A /><B />{/if}
<output>{$s1} {$s2}</output>
