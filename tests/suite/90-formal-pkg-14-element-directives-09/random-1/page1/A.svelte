<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, u, f, xs, fns, children } = $props();
	$effect.pre(callback('pre p2'));
	$effect(callback('e2()', '~e2'));
	$effect(callback('e3()', '~e3'));
</script>

<svelte:element this={u} {@attach n % 2 ? fns.d25 : f}>{#if c}text{:else}text{n}{/if}</svelte:element>{#each xs as x (x)}<i {@attach fns.d29} data-n={n}>{x}</i>{@render children()}{/each}{#each xs as x (x)}<i style:color={c ? "red" : null}>{x}</i>{#if n % 2}<b use:fns.d30 class:on={c}></b>{n}{/if}<div use:fns.d33 use:fns.d34 style:color={c ? "red" : null}>texttext<b use:fns.d39 {@attach c && fns.d40} data-n={n}></b></div>{/each}
