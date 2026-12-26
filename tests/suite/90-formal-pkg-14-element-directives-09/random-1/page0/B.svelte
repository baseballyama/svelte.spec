<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, u, f, fns } = $props();
	$effect(callback('e4()', '~e4'));
</script>

<svelte:element this={u} {@attach n % 2 ? fns.d25 : f} use:fns.d26 data-n={n}>texttext<b {@attach c && fns.d28} {@attach c && fns.d29} data-n={n}></b></svelte:element>
