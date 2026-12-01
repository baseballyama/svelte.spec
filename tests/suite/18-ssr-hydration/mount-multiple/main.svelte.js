import { mount, unmount, flushSync } from 'svelte';
import App from './App.svelte';

export function run(target) {
	const a = mount(App, { target, props: { name: 'a' } });
	const b = mount(App, { target, props: { name: 'b' } });
	flushSync();
	const steps = [target.innerHTML];
	target.querySelectorAll('button')[1].click();
	flushSync();
	steps.push(target.innerHTML);
	unmount(a);
	steps.push(target.innerHTML);
	unmount(b);
	steps.push(target.innerHTML);
	return steps;
}
