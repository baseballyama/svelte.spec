<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, f, fns } = $props();
	$effect(callback('e4()', '~e4'));
</script>

<section style:color={c ? "red" : null}>{n}text{n}</section>{#if !c}{n}{/if}<section use:fns.d44>text<b {@attach c && fns.d47} use:fns.d48 use:fns.d49 style:color={c ? "red" : null}></b><b use:fns.d50 {@attach n % 2 ? fns.d51 : f} data-n={n}></b></section>
