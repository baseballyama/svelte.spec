<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, xs, fns } = $props();
	$effect(callback('e4()', '~e4'));
</script>

{#each xs as x (x)}<i use:fns.d8 {@attach fns.d9} style:color={c ? "red" : null}>{x}</i>text{/each}<section>{n}{n}<b {@attach c && fns.d14} {@attach fns.d15}></b></section>
