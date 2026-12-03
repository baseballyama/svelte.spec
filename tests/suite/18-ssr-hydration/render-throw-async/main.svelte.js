import { render } from 'svelte/server';
import Script from './Script.svelte';
import Template from './Template.svelte';

export async function run() {
	const errors = (globalThis.__ssr18_errors = { late: new Error('late'), tpl: new Error('tpl') });
	const out = [];
	for (const C of [Script, Template]) {
		try {
			await render(C);
			out.push('no error');
		} catch (e) {
			// the same exception object (messages are not compared)
			out.push(e === errors.late ? 'late' : e === errors.tpl ? 'tpl' : 'other');
		}
	}
	delete globalThis.__ssr18_errors;
	return out;
}
