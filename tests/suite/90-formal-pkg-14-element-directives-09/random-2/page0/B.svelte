<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, xs, fns } = $props();
	$effect(callback('e4()', '~e4'));
</script>

{#each xs as x (x)}<i {@attach fns.d34} style:color={c ? "red" : null}>{x}</i>text{n}{n}{/each}<div {@attach fns.d39}><b {@attach c && fns.d40} {@attach fns.d41} style:color={c ? "red" : null}></b>text<b class:on={c}></b></div>text
