<script module>
	import * as svelte from 'svelte';
	import App from './App.svelte';
	import { run } from './run.js';
	import { v, client, refs } from './values.svelte.js';
</script>

<script>
	export const api = { svelte, App, run, v, client, refs };
</script>

<App />
