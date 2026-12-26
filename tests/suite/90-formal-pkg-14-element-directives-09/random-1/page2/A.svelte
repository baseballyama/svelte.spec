<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	import B from './B.svelte';
	let { n, c, t, u, f, xs, fns } = $props();
	$effect.pre(callback('pre p2'));
	$effect(callback('e2()', '~e2'));
	$effect(callback('e3()', '~e3'));
</script>

{#key n}<svelte:element this={t} style:color={c ? "red" : null}>{n}</svelte:element><svelte:element this={t} use:fns.d33><b class:on={c}></b>texttext</svelte:element>{/key}{#if n % 2}{#key n}{n}{n}{/key}{#each xs as x (x)}<i {@attach n % 2 ? fns.d37 : f} {@attach fns.d38} use:fns.d39 style:color={c ? "red" : null}>{x}</i>{n}<b class:on={c}></b>{/each}{#key n}{n}<b style:color={c ? "red" : null}></b>{/key}{:else}<B {fns} {n} {c} {t} {u} {f} {xs}>{n}</B>{/if}
