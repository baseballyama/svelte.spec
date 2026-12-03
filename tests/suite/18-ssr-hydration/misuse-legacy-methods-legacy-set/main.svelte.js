import { mount, unmount } from 'svelte';
import App from './App.svelte';

export function call(target, method) {
	const app = mount(App, { target });
	try {
		app[method]({ name: 'y' });
	} finally {
		unmount(app);
	}
}
