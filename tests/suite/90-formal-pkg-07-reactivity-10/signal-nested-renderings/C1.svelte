<script>
	import { getAbortSignal } from 'svelte';
	import { render } from 'svelte/server';
	import C2 from './C2.svelte';
	import { V, api } from './api.js';

	api.call('getAbortSignal', () => getAbortSignal());
	api.read(render(C2, api.options));
	api.call('getAbortSignal', () => getAbortSignal());
</script>

{api.none(api.call('getAbortSignal', () => getAbortSignal()))}
