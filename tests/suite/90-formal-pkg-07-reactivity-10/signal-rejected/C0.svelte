<script>
	import { getAbortSignal } from 'svelte';
	import { V, api } from './api.js';

	api.call('getAbortSignal', () => getAbortSignal());
	V[0] = await api.host(0);
	api.call('getAbortSignal', () => getAbortSignal());
</script>


