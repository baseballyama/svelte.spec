<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, xs, fns, children } = $props();
	$effect.pre(callback('pre p2'));
	$effect(callback('e2()', '~e2'));
	$effect(callback('e3()', '~e3'));
</script>

<div use:fns.d28>{#each xs as x (x)}<i class:on={c}>{x}</i>{n}<b {@attach fns.d32} style:color={c ? "red" : null}></b>{/each}</div>{@render children()}
