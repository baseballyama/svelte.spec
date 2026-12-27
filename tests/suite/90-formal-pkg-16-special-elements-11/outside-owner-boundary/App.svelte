<script>
	import { f, handler, source } from './lib.svelte.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';
</script>

<svelte:boundary onerror={handler('owner1')}><svelte:boundary><C1 /></svelte:boundary></svelte:boundary><svelte:boundary onerror={handler('owner2')}><C3 /></svelte:boundary><svelte:boundary onerror={handler('owner3')}><C5 /></svelte:boundary>{#if true}{f('rest', {}, () => source.a)}{/if}
