import App from './App.svelte';

export function run(target) {
	// @ts-ignore
	new App({ target, props: { name: 'x' } });
}
