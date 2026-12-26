<svelte:options runes={true} />

<script>
	import { f2 } from './helpers.svelte.js';
	import C4 from './C4.svelte';

	let { children } = $props();
	f2();
</script>

{@render children?.()}
{@render children?.()}
<C4>
	{@render children?.()}
</C4>
