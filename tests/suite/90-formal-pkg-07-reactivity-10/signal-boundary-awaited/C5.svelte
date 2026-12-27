<script>
	import { settled, getAbortSignal } from 'svelte';
	import { V, api } from './api.js';

	V[5] = await api.call('settled', () => settled());
	api.call('getAbortSignal', () => getAbortSignal());
	api.raise('again');
</script>


