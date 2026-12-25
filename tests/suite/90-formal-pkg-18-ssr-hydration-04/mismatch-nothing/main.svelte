<script>
	import * as svelte from 'svelte';
	import App from './App.svelte';
	import { cells } from './state.svelte.js';
	export const api = { svelte, App, cells };
</script>

<App />
