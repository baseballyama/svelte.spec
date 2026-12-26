<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, t, fns } = $props();
	$effect(callback('e4()', '~e4'));
</script>

<svelte:element this={t} class:on={c}><b data-n={n}></b>text<b use:fns.d55 {@attach fns.d56} style:color={c ? "red" : null}></b></svelte:element>
