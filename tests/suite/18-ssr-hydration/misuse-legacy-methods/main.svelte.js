import { mount } from 'svelte';
import App from './App.svelte';

export function run(target) {
	const app = mount(App, { target });
	const thrown = [];
	for (const m of ['$set', '$on']) {
		try {
			app[m]();
		} catch (e) {
			thrown.push(m);
		}
	}
	return { app, keys: ['$set', '$on', '$destroy'].filter((k) => typeof app[k] === 'function'), thrown };
}
