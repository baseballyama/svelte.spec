<script>
	import { getAbortSignal } from 'svelte';
	import { V, api } from './api.js';

	V[0] = await api.host(0);
	api.call('getAbortSignal', () => getAbortSignal());
	api.raise('late');
</script>


