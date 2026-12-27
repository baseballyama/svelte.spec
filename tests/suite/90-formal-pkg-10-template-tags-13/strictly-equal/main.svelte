<script>
	import * as svelte from 'svelte';
	import App from './App.svelte';
	import { v, o } from './values.svelte.js';

	export const api = { svelte, App, v, o };
</script>

<App />
