<script>
	import { onDestroy, untrack, getAbortSignal } from 'svelte';
	import { V, api } from './api.js';

	onDestroy(() => (api.call('getAbortSignal', () => getAbortSignal()), api.call('untrack', () => untrack(() => api.call('getAbortSignal', () => getAbortSignal())))));
	api.call('getAbortSignal', () => getAbortSignal());
</script>


