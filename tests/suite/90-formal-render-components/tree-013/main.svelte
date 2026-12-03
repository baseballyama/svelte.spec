<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":1,"s0":0,"s2":1,"s5":1,"s4":null,"s6":1,"s7":0,"s3":0});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder, context: new Map([["b",5]]) });
	});
</script>

<button id="b1" onclick={() => {
	st.s0 = 1;
	st.s2 = 0;
	st.s3 = 0;
}}>1</button>
<button id="b2" onclick={() => {
	st.s2 = 1;
	st.s5 = 0;
}}>2</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
