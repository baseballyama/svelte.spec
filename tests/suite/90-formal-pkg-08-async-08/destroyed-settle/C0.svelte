<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import { api, alive } from './api.svelte.js';

	api.say(1);
</script>

{#if alive[1]}<C1 />{/if}
{#if alive[2]}<C2 />{/if}
{#if alive[3]}<C3 />{/if}
{#if alive[4]}<C4 />{/if}
{#if alive[5]}<C5 />{/if}
