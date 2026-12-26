import { mount } from 'svelte';
import App from './App.svelte';
import { api, inputs } from './api.svelte.js';

export { api };

export { mount_app as mount };
export let instance;
const mount_app = (target) => { instance = mount(App, { target }); };

export function input(i) {
	const [[name, args]] = Object.entries(i);
	inputs[name](args);
}
