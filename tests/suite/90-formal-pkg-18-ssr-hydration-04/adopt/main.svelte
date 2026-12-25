<script>
	import * as svelte from 'svelte';
	import App from './App.svelte';
	import Other from './Other.svelte';
	import { cells } from './state.svelte.js';
	export const api = { svelte, App, Other, cells };
</script>

<App />
