<script>
	import { handler } from './lib.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
</script>

<svelte:boundary onerror={handler('content')}><C1 /></svelte:boundary><svelte:boundary onerror={handler('owner')}><C2 /></svelte:boundary><svelte:boundary onerror={handler('owner2')}><C3 /></svelte:boundary>
