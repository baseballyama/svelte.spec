import { flushSync, untrack, tick, settled } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import { V, api } from './api.js';

export { api };

export const codes = [
	() => (api.then(api.call('tick', () => tick()), (v) => ((V[0] = v), api.say('tick'))), api.then(api.call('settled', () => settled()), (v) => ((V[0] = v), api.say('settled'))), api.call('flushSync', () => flushSync()), api.say('module'), api.call('untrack', () => untrack(() => api.call('flushSync', () => flushSync()))), api.say('end')),
	() => (api.read(render(C0, api.options)), api.call('flushSync', () => flushSync()), api.say('end'))
];
