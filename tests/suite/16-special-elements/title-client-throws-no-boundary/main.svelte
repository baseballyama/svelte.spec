<script>
	import { mount, flushSync } from 'svelte';
	import App from './App.svelte';
	export function run(target) {
		document.title = 'before';
		mount(App, { target });
		flushSync();
	}
</script>
