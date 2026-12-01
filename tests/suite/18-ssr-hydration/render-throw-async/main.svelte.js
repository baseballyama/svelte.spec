import { render } from 'svelte/server';
import Script from './Script.svelte';
import Template from './Template.svelte';

export async function run() {
	const out = [];
	for (const C of [Script, Template]) {
		try {
			await render(C);
			out.push('no error');
		} catch (e) {
			out.push(e.message);
		}
	}
	return out;
}
