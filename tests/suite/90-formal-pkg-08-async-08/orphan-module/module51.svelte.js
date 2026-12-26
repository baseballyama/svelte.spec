import { api } from './api.svelte.js';

api.say(4);
const x0 = await api.load(2);
api.say(5);
const x1 = $derived(await api.load(3));
api.say(6);
