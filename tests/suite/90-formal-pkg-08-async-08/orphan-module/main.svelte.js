import { mount } from 'svelte';
import App from './App.svelte';
import { api, inputs } from './api.svelte.js';

export { api };

const modules = {
	50: () => import('./module50.svelte.js'),
	51: () => import('./module51.svelte.js')
};

export { mount_app as mount };
export let instance;
const mount_app = (target) => { instance = mount(App, { target }); };

export function input(i) {
	if ('module' in i) return void modules[i.module]().catch(api.rejected);
	const [[name, args]] = Object.entries(i);
	inputs[name](args);
}
