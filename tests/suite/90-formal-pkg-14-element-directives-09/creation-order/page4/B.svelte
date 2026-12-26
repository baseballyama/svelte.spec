<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, f, xs, fns, children } = $props();
	$effect(callback('e4()', '~e4'));
</script>

{@render children()}{#each xs as x (x)}<i {@attach n % 2 ? fns.d48 : f} style:color={c ? "red" : null}>{x}</i>{n}{/each}
