import { flushSync, untrack } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C2 from './C2.svelte';
import { V, api } from './api.js';

export { api };

export const codes = [
	() => (api.say(api.call('flushSync', () => flushSync())), (V[0] = 1), api.say(api.call('untrack', () => untrack(() => ((V[0] = (V[0] + 1)), api.call('flushSync', () => flushSync()), api.call('untrack', () => untrack(() => (V[0] + 40))))))), api.say(V[0])),
	() => (api.attempt(() => api.call('untrack', () => untrack(() => ((V[0] = (V[0] + 1)), api.raise('e'), (V[0] = 100)))), (e) => ((V[1] = e), api.say(V[1]))), api.say(V[0]), api.call('untrack', () => untrack(() => undefined))),
	() => api.read(render(C0, api.options)),
	() => api.attempt(() => api.read(render(C2, api.options)), (e) => ((V[1] = e), api.say(V[1])))
];
