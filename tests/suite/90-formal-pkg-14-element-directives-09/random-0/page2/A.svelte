<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	import B from './B.svelte';
	let { n, c, t, u, f, xs, fns, children } = $props();
	$effect.pre(callback('pre p2'));
	$effect(callback('e2()', '~e2'));
	$effect(callback('e3()', '~e3'));
</script>

<section class:on={c}><div {@attach c && fns.d32} {@attach n % 2 ? fns.d33 : f} class:on={c}><b class:on={c}></b></div>{#each xs as x (x)}<i use:fns.d34>{x}</i>{/each}{@render children()}</section><svelte:element this={u} data-n={n}><section {@attach fns.d35} {@attach fns.d36} style:color={c ? "red" : null}>{n}{n}</section><div {@attach fns.d40} {@attach n % 2 ? fns.d41 : f} class:on={c}>{n}text<b {@attach n % 2 ? fns.d44 : f} class:on={c}></b></div></svelte:element><svelte:element this={t} {@attach n % 2 ? fns.d45 : f} {@attach fns.d46} {@attach fns.d47} data-n={n}><B {fns} {n} {c} {t} {u} {f} {xs}><b style:color={c ? "red" : null}></b>text{n}</B><B {fns} {n} {c} {t} {u} {f} {xs}>{n}</B>{#each xs as x (x)}<i {@attach fns.d49} {@attach n % 2 ? fns.d50 : f} class:on={c}>{x}</i>{n}{n}{/each}</svelte:element>
