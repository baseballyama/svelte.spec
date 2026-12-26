<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, t, u, f, fns } = $props();
	$effect.pre(callback('pre p2'));
	$effect(callback('e2()', '~e2'));
	$effect(callback('e3()', '~e3'));
</script>

<svelte:element this={u} {@attach c && fns.d34} {@attach n % 2 ? fns.d35 : f} class:on={c}><svelte:element this={u} {@attach fns.d36} use:fns.d37>texttext</svelte:element></svelte:element><svelte:element this={t} style:color={c ? "red" : null}>{#if n % 2}<b {@attach n % 2 ? fns.d41 : f} class:on={c}></b>text{:else}text{n}text{/if}<section {@attach c && fns.d47} data-n={n}>texttext</section></svelte:element>
