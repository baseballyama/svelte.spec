<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, u, fns } = $props();
	$effect(callback('e4()', '~e4'));
</script>

<svelte:element this={u} use:fns.d51 style:color={c ? "red" : null}><b data-n={n}></b></svelte:element>
