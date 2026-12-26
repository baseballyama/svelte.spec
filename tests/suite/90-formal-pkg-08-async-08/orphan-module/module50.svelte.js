import { api } from './api.svelte.js';

api.say(2);
const x0 = $derived(await api.load(1));
api.say(3);
