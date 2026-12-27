<script>
	import { getAbortSignal } from 'svelte';
	import { render } from 'svelte/server';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import { V, api } from './api.js';

	api.call('getAbortSignal', () => getAbortSignal());
	api.read(render(C2, api.options));
	api.attempt(() => api.read(render(C3, api.options)), (e) => ((V[0] = e), (api.say(V[0]), api.call('getAbortSignal', () => getAbortSignal()))));
	api.attempt(() => api.read(render(C4, api.options)), (e) => ((V[0] = e), (api.say(V[0]), api.call('getAbortSignal', () => getAbortSignal()))));
</script>


