<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":1,"s2":1,"s3":2,"s4":1,"s0":1,"s6":0,"s5":0,"s8":null,"s9":1,"s7":1});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder, context: new Map([["b",5]]) });
	});
</script>

<button id="b1" onclick={() => {
	st.s8 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s0 = null;
	st.s6 = null;
	st.s8 = 0;
}}>2</button>
<button id="b3" onclick={() => {
	st.s0 = null;
	st.s8 = null;
}}>3</button>
<button id="b4" onclick={() => {
	st.s7 = 2;
}}>4</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
