<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":0,"s2":1,"s0":0,"s4":0,"s6":0,"s5":0,"s7":0,"s9":2,"s10":0,"s8":null,"s3":1,"s12":1,"s11":1});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder, context: new Map([]) });
	});
</script>

<button id="b1" onclick={() => {
	st.s3 = null;
	st.s6 = 0;
	st.s6 = 1;
	st.s3 = 1;
	st.s1 = 2;
}}>1</button>
<button id="b2" onclick={() => {
	st.s1 = 2;
	st.s0 = null;
	st.s0 = 0;
	st.s1 = 1;
	st.s11 = null;
}}>2</button>
<button id="b3" onclick={() => {
	st.s3 = null;
	st.s6 = null;
	st.s5 = 1;
	st.s5 = 0;
}}>3</button>
<button id="b4" onclick={() => {
	st.s0 = null;
	st.s0 = 0;
	st.s1 = 0;
	st.s2 = 1;
	st.s2 = 0;
}}>4</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
