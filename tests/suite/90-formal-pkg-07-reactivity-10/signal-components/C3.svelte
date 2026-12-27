<script>
	import { getAbortSignal } from 'svelte';
	import C4 from './C4.svelte';
	import { V, api } from './api.js';

	api.call('getAbortSignal', () => getAbortSignal());
</script>

<C4 />
