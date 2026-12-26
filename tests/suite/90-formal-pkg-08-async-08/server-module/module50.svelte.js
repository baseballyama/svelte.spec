import { api } from './api.svelte.js';

api.say(1);
const x0 = $derived(await api.load(0));
api.say(x0);
const x1 = $derived(await api.load(1));
api.say(x0 + x1);
const x2 = await api.load(2);
const x3 = $derived(await api.load(3));
api.say(x3);
