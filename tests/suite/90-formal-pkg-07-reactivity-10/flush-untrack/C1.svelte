<script>
	import { flushSync, untrack } from 'svelte';
	import { V, api } from './api.js';

	api.call('untrack', () => untrack(() => api.call('flushSync', () => flushSync())));
	(V[1] = (V[1] + 1));
</script>

{api.none(api.call('untrack', () => untrack(() => api.call('untrack', () => untrack(() => (V[1] = (V[1] + 1)))))))}
