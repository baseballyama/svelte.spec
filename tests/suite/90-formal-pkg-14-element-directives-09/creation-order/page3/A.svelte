<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, f, xs, fns } = $props();
	$effect.pre(callback('pre p2'));
	$effect(callback('e2()', '~e2'));
	$effect(callback('e3()', '~e3'));
</script>

{#if c}<section {@attach c && fns.d39} style:color={c ? "red" : null}>{n}{n}{n}</section>{:else}{#if !c}text<b {@attach n % 2 ? fns.d49 : f} {@attach fns.d50}></b>{/if}{/if}{#if n % 2}{#if n % 2}{n}{/if}{#key n}{n}texttext{/key}<div {@attach fns.d58} {@attach c && fns.d59} style:color={c ? "red" : null}>{n}text</div>{:else}{#each xs as x (x)}<i {@attach n % 2 ? fns.d63 : f} {@attach c && fns.d64}>{x}</i>{/each}{/if}
