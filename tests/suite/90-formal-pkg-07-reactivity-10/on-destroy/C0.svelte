<script>
	import { onDestroy, flushSync, untrack, tick, settled, getAbortSignal } from 'svelte';
	import { V, api } from './api.js';

	onDestroy(() => (api.call('getAbortSignal', () => getAbortSignal()), api.call('flushSync', () => flushSync()), api.say(api.call('untrack', () => untrack(() => (api.call('getAbortSignal', () => getAbortSignal()), 7)))), api.then(api.call('tick', () => tick()), (v) => ((V[0] = v), api.say(V[0]))), api.then(api.call('settled', () => settled()), (v) => ((V[0] = v), api.say(V[0]))), api.call('getAbortSignal', () => getAbortSignal())));
	api.call('getAbortSignal', () => getAbortSignal());
</script>

{api.none(api.call('getAbortSignal', () => getAbortSignal()))}
