<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s2":1,"s3":2,"s4":2,"s1":1,"s0":null});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder, context: new Map([["b",5]]) });
	});
</script>

<button id="b1" onclick={() => {
	st.s0 = null;
	st.s1 = 0;
	st.s0 = 2;
	st.s1 = 2;
	st.s3 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s4 = null;
	st.s0 = 2;
	st.s0 = null;
}}>2</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
