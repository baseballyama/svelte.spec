import { tick, settled } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C1 from './C1.svelte';
import C2 from './C2.svelte';
import C3 from './C3.svelte';
import { V, api } from './api.js';

export { api };

export const codes = [
	() => ((V[0] = 1), api.then(api.call('tick', () => tick()), (v) => ((V[0] = v), (api.say(V[0]), (V[0] = 1), api.then(api.call('settled', () => settled()), (v) => ((V[0] = v), api.say(V[0]))))))),
	() => ((V[1] = 1), (V[2] = 1), api.read(render(C0, api.options))),
	() => ((V[0] = 1), (V[1] = 1), api.start(render(C1, api.options))),
	() => ((V[0] = 1), api.start(render(C2, api.options))),
	() => ((V[0] = 1), api.start(render(C3, api.options)))
];
