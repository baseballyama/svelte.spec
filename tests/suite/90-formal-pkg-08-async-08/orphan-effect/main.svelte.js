import { mount } from 'svelte';
import App from './App.svelte';
import { api, inputs } from './api.svelte.js';

export { api };

/** The code of the event handlers. */
const handlers = [
	async () => {
		api.say(2);
		const x0 = $derived(await api.load(1));
		api.say(3);
	},
	async () => {
		api.say(4);
		const x1 = await api.load(2);
		api.say(5);
		const x0 = $derived(await api.load(3));
		api.say(6);
	}
];

export { mount_app as mount };
export let instance;
const mount_app = (target) => { instance = mount(App, { target }); };

export function input(i) {
	if ('handler' in i) return void $effect.root(() => { $effect(() => { handlers.shift()().catch(api.rejected); }); });
	const [[name, args]] = Object.entries(i);
	inputs[name](args);
}
