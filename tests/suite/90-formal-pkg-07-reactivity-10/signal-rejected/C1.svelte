<script>
	import { getAbortSignal } from 'svelte';
	import { V, api } from './api.js';

	api.call('getAbortSignal', () => getAbortSignal());
	V[1] = await api.host(1);
	api.call('getAbortSignal', () => getAbortSignal());
	api.raise('thrown');
</script>


