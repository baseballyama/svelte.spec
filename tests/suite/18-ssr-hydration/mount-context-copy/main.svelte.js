import { mount, unmount, flushSync } from 'svelte';
import App from './App.svelte';

export function run(target) {
	const context = new Map([['given', 'G']]);
	const app = mount(App, { target, context });
	flushSync();
	const html = target.innerHTML;
	unmount(app);
	return { html, keys: [...context.keys()] };
}
