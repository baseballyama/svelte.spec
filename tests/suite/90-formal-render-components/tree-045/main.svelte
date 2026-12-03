<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder, context: new Map([["b",5]]) });
	});
</script>


<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
