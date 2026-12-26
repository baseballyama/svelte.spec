<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, t, u, f, xs, fns } = $props();
	$effect.pre(callback('pre p2'));
	$effect(callback('e2()', '~e2'));
	$effect(callback('e3()', '~e3'));
</script>

<div use:fns.d12><svelte:element this={t} {@attach n % 2 ? fns.d13 : f} {@attach c && fns.d14} data-n={n}><b data-n={n}></b></svelte:element>{#if !c}text{n}<b style:color={c ? "red" : null}></b>{/if}{#each xs as x (x)}<i {@attach n % 2 ? fns.d17 : f} {@attach n % 2 ? fns.d18 : f} class:on={c}>{x}</i>{n}<b use:fns.d20 {@attach n % 2 ? fns.d21 : f}></b><b class:on={c}></b>{/each}</div>{#key n}<svelte:element this={u} {@attach n % 2 ? fns.d22 : f} {@attach fns.d23}>{n}</svelte:element>{/key}
