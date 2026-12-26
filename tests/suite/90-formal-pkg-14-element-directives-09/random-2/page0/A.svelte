<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, t, f, xs, fns } = $props();
	$effect.pre(callback('pre p2'));
	$effect(callback('e2()', '~e2'));
	$effect(callback('e3()', '~e3'));
</script>

<div {@attach n % 2 ? fns.d12 : f} class:on={c}>{#if c}text{n}{:else}texttext{n}{/if}<svelte:element this={t} style:color={c ? "red" : null}><b></b>{n}text</svelte:element></div>{#each xs as x (x)}<i class:on={c}>{x}</i>{#if c}text{n}text{:else}<b use:fns.d25 {@attach c && fns.d26} style:color={c ? "red" : null}></b>text{/if}<section {@attach fns.d28} use:fns.d29 {@attach fns.d30} class:on={c}><b {@attach n % 2 ? fns.d31 : f} data-n={n}></b><b use:fns.d32 {@attach n % 2 ? fns.d33 : f} style:color={c ? "red" : null}></b></section>{/each}
