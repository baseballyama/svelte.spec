<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, f, fns, children } = $props();
	$effect.pre(callback('pre p2'));
	$effect(callback('e2()', '~e2'));
	$effect(callback('e3()', '~e3'));
</script>

{@render children()}{#if n % 2}{#key n}{n}{/key}{:else}{#if n % 2}<b {@attach c && fns.d4} {@attach n % 2 ? fns.d5 : f} class:on={c}></b>text{/if}{#key n}<b class:on={c}></b>{/key}{/if}
