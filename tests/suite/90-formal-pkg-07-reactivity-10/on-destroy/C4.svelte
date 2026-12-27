<script>
	import { onDestroy, getAbortSignal } from 'svelte';
	import { V, api } from './api.js';

	onDestroy(() => (api.call('getAbortSignal', () => getAbortSignal()), api.raise('from the callback')));
	api.call('getAbortSignal', () => getAbortSignal());
</script>


