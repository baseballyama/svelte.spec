<script>
	import App from './App.svelte';
	import { ops, start } from './lib.svelte.js';
	export { ops };
	export const mounted = () => start(App);
</script>
