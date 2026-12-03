<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s0":0,"s2":0,"s1":null,"s4":2,"s6":null,"s5":0,"s3":0});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder, context: new Map([["b",5]]) });
	});
</script>

<button id="b1" onclick={() => {
	st.s1 = 1;
	st.s2 = 1;
	st.s6 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s0 = null;
	st.s4 = 0;
	st.s6 = 0;
}}>2</button>
<button id="b3" onclick={() => {
	st.s0 = null;
}}>3</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
