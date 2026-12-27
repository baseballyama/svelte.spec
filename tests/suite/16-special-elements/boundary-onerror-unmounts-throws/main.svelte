<script>
	import { mount, unmount } from 'svelte';
	import App from './App.svelte';

	let div;
	let app;

	export function start() {
		app = mount(App, {
			target: div,
			props: {
				onerror() {
					console.log('onerror');
					unmount(app);
					throw new Error('discarded');
				}
			}
		});
	}
	export function update() {
		app.fail();
	}
</script>

<svelte:boundary onerror={() => console.log('outer')}>
	<div bind:this={div}></div>
</svelte:boundary>
