<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, u, f, fns } = $props();
	$effect(callback('e4()', '~e4'));
</script>

{#if n % 2}{n}{:else}<b use:fns.d18 use:fns.d19 style:color={c ? "red" : null}></b>text<b {@attach n % 2 ? fns.d21 : f} use:fns.d22 data-n={n}></b>{/if}<svelte:element this={u} {@attach fns.d23} {@attach fns.d24} {@attach c && fns.d25} class:on={c}>{n}{n}</svelte:element>
