<script>
	import { getAbortSignal } from 'svelte';
	import { V, api } from './api.js';

	V[1] = await api.host(1);
	api.call('getAbortSignal', () => getAbortSignal());
	V[1] = await api.host(2);
	api.call('getAbortSignal', () => getAbortSignal());
</script>


