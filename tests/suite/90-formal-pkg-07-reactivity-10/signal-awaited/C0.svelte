<script>
	import { untrack, getAbortSignal } from 'svelte';
	import C1 from './C1.svelte';
	import { V, api } from './api.js';

	api.call('getAbortSignal', () => getAbortSignal());
	V[0] = await api.host(0);
	api.call('getAbortSignal', () => getAbortSignal());
	api.call('untrack', () => untrack(() => api.call('getAbortSignal', () => getAbortSignal())));
	V[1] = await api.host(2);
	api.call('getAbortSignal', () => getAbortSignal());
</script>

<C1 />
