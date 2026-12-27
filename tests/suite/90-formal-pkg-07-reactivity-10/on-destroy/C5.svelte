<script>
	import { onDestroy, flushSync, untrack, getAbortSignal } from 'svelte';
	import { V, api } from './api.js';

	onDestroy(() => (api.call('flushSync', () => flushSync()), api.call('getAbortSignal', () => getAbortSignal()), api.call('untrack', () => untrack(() => api.call('getAbortSignal', () => getAbortSignal())))));
	api.call('getAbortSignal', () => getAbortSignal());
	V[0] = await api.host(0);
	api.call('getAbortSignal', () => getAbortSignal());
</script>


