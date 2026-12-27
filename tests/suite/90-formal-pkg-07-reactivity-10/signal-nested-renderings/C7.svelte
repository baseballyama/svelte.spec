<script>
	import { getAbortSignal } from 'svelte';
	import { render } from 'svelte/server';
	import C8 from './C8.svelte';
	import { V, api } from './api.js';

	api.read(render(C8, api.options));
	api.call('getAbortSignal', () => getAbortSignal());
</script>


