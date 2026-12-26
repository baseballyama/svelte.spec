<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, fns } = $props();
	$effect(callback('e4()', '~e4'));
</script>

{#if c}<b use:fns.d19 data-n={n}></b><b {@attach fns.d20} use:fns.d21 data-n={n}></b>{n}{:else}texttext{/if}{#if n % 2}texttext{n}{/if}
