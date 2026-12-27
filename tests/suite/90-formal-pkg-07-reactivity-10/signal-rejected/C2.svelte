<script>
	import { getAbortSignal } from 'svelte';
	import { V, api } from './api.js';

	api.call('getAbortSignal', () => getAbortSignal());
	V[2] = await api.host(2);
	api.call('getAbortSignal', () => getAbortSignal());
</script>


