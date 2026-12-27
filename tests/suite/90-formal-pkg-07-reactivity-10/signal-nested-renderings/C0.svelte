<script>
	import { untrack, getAbortSignal } from 'svelte';
	import { render } from 'svelte/server';
	import C1 from './C1.svelte';
	import C4 from './C4.svelte';
	import C6 from './C6.svelte';
	import { V, api } from './api.js';

	api.call('getAbortSignal', () => getAbortSignal());
	api.read(render(C1, api.options));
	api.call('getAbortSignal', () => getAbortSignal());
	api.attempt(() => api.read(render(C4, api.options)), (e) => ((V[0] = e), (api.say(V[0]), api.call('getAbortSignal', () => getAbortSignal()))));
	api.call('untrack', () => untrack(() => api.read(render(C6, api.options))));
	api.call('getAbortSignal', () => getAbortSignal());
</script>

{api.none(api.call('getAbortSignal', () => getAbortSignal()))}
