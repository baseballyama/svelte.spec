import { mount, unmount, flushSync } from 'svelte';
import App from './App.svelte';

export function run(target) {
	target.innerHTML = '<hr>';
	const a = mount(App, { target, props: { name: 'a' } });
	flushSync();
	const b = mount(App, { target, anchor: target.querySelector('button'), props: { name: 'b' } });
	flushSync();
	const steps = [target.innerHTML];
	target.querySelectorAll('button')[1].click();
	flushSync();
	steps.push(target.innerHTML);
	unmount(b);
	flushSync();
	steps.push(target.innerHTML);
	target.querySelector('button').click();
	flushSync();
	steps.push(target.innerHTML);
	unmount(a);
	steps.push(target.innerHTML);
	target.innerHTML = '';
	return steps;
}
