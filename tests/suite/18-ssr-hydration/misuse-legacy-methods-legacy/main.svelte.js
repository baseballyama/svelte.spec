import { mount, unmount } from 'svelte';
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
	const result = { keys: ['$set', '$on', '$destroy'].filter((k) => typeof app[k] === 'function'), codes, greet: app.greet(), html: target.innerHTML };
	unmount(app);
	return result;
}

export function destroy(target) {
	const app = mount(App, { target });
	try {
		app.$destroy();
	} finally {
		unmount(app);
	}
}
