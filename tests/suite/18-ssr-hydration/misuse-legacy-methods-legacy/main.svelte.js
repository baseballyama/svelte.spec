import { mount, unmount, flushSync } from 'svelte';
import App from './App.svelte';

export function run(target) {
	const app = mount(App, { target, props: { name: 'x' } });
	const codes = [];
	for (const m of ['$set', '$on', '$destroy']) {
		try {
			app[m]({ name: 'y' });
			codes.push(m + ' returned');
		} catch (e) {
			codes.push(m + ' threw');
		}
	}
	flushSync();
	const result = { keys: ['$set', '$on', '$destroy'].filter((k) => typeof app[k] === 'function'), codes, greet: app.greet(), html: target.innerHTML };
	unmount(app);
	return result;
}

export function call(target, method) {
	const app = mount(App, { target });
	try {
		app[method]({ name: 'y' });
	} finally {
		unmount(app);
	}
}
