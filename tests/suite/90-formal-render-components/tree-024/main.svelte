<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":2,"s0":0});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder });
	});
</script>

<button id="b1" onclick={() => {
	st.s0 = null;
	st.s1 = 0;
}}>1</button>
<button id="b2" onclick={() => {
	st.s0 = null;
}}>2</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
