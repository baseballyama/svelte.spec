<script>
	import { getAbortSignal } from 'svelte';
	import { render } from 'svelte/server';
	import C3 from './C3.svelte';
	import { V, api } from './api.js';

	V[2] = await api.host(1);
	api.call('getAbortSignal', () => getAbortSignal());
	api.read(render(C3, api.options));
	api.call('getAbortSignal', () => getAbortSignal());
</script>


