<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, u, f, fns } = $props();
	$effect(callback('e4()', '~e4'));
</script>

<div {@attach fns.d65} data-n={n}>text<b {@attach n % 2 ? fns.d66 : f} {@attach n % 2 ? fns.d67 : f} style:color={c ? "red" : null}></b></div><svelte:element this={u} {@attach c && fns.d68} {@attach c && fns.d69} class:on={c}><b {@attach c && fns.d70} use:fns.d71 use:fns.d72 data-n={n}></b>{n}text</svelte:element>
