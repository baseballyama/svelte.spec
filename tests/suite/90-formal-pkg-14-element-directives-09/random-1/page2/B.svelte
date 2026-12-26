<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, u, f, fns } = $props();
	$effect(callback('e4()', '~e4'));
</script>

{#if n % 2}texttext<b {@attach c && fns.d42} {@attach n % 2 ? fns.d43 : f} data-n={n}></b>{:else}text{/if}<svelte:element this={u} data-n={n}><b {@attach n % 2 ? fns.d44 : f} {@attach c && fns.d45} use:fns.d46 class:on={c}></b><b style:color={c ? "red" : null}></b></svelte:element><svelte:element this={u} {@attach fns.d47} {@attach c && fns.d48} {@attach fns.d49}>text</svelte:element>
