<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { f, fns } = $props();
</script>

<svelte:window use:fns.window2 {@attach f} {@attach fns.window2x} /><svelte:document use:fns.document2 {@attach f} {@attach fns.document2x} /><svelte:body use:fns.body2 {@attach f} {@attach fns.body2x} /><div {@attach fns.b2}></div>
