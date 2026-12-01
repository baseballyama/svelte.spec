import { mount } from 'svelte';
import App from './App.svelte';

export function run(target, method) {
	const app = mount(App, { target });
	app[method]({});
}
