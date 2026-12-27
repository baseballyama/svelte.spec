<script>
	import { render } from 'svelte/server';
	import App from './App.svelte';
	import { ops, server, start } from './lib.svelte.js';
	export { ops };
	// The harness renders this component on the server first; that instance records the output of App, and the one of the client uses it.
	globalThis.__reset_html ??= server(render, App);
	export const mounted = (warnings) => {
		const html = globalThis.__reset_html;
		delete globalThis.__reset_html;
		return start(App, warnings, html);
	};
</script>
