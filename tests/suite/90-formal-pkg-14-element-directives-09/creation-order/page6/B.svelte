<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, t, f, fns } = $props();
	$effect(callback('e4()', '~e4'));
</script>

<svelte:element this={t} {@attach fns.d31} {@attach fns.d32} class:on={c}><b use:fns.d33 style:color={c ? "red" : null}></b></svelte:element><svelte:element this={t} use:fns.d34 style:color={c ? "red" : null}><b class:on={c}></b>text{n}</svelte:element><div {@attach n % 2 ? fns.d38 : f} {@attach fns.d39} data-n={n}>text</div>
