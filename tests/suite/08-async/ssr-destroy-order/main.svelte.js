import { render } from 'svelte/server';
import Root from './Root.svelte';
import { destroyed } from './log.js';

export async function run() {
	destroyed.length = 0;
	const { body } = await render(Root);
	return { body, destroyed: [...destroyed] };
}
