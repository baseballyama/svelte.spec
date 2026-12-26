<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import { api, alive } from './api.svelte.js';

</script>

{#if alive[1]}<C1 />{/if}
{#if alive[2]}<C2 />{/if}
