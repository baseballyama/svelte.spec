<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	import B from './B.svelte';
	let { n, c, t, u, f, xs, fns, children } = $props();
	$effect.pre(callback('pre p2'));
	$effect(callback('e2()', '~e2'));
	$effect(callback('e3()', '~e3'));
</script>

<B {fns} {n} {c} {t} {u} {f} {xs}>{@render children()}<svelte:element this={u} class:on={c}><b {@attach c && fns.d23} {@attach c && fns.d24} style:color={c ? "red" : null}></b></svelte:element></B><div class:on={c}>{#if c}<b {@attach n % 2 ? fns.d25 : f} {@attach c && fns.d26} {@attach n % 2 ? fns.d27 : f} style:color={c ? "red" : null}></b>{/if}{#if !c}<b style:color={c ? "red" : null}></b>{n}{:else}texttext{/if}{#if c}<b {@attach fns.d31} {@attach c && fns.d32} {@attach c && fns.d33} data-n={n}></b>{n}{:else}<b use:fns.d35></b>{/if}</div>{#if c}<svelte:element this={u} {@attach n % 2 ? fns.d36 : f} data-n={n}>{n}text<b {@attach fns.d41} use:fns.d42 data-n={n}></b></svelte:element><section {@attach c && fns.d43} data-n={n}>texttext</section>{/if}
