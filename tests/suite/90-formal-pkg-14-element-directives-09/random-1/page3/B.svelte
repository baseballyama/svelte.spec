<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, u, xs, fns } = $props();
	$effect(callback('e4()', '~e4'));
</script>

{#each xs as x (x)}<i use:fns.d12 style:color={c ? "red" : null}>{x}</i>{/each}<svelte:element this={u} use:fns.d13 class:on={c}>{n}{n}<b></b></svelte:element><b {@attach c && fns.d18} use:fns.d19 data-n={n}></b>
