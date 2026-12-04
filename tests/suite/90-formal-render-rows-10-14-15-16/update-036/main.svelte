<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":1,"s2":1,"s3":2,"s0":null,"s6":2,"s5":0,"s4":0,"s8":0,"s7":0});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder });
	});
</script>

<button id="b1" onclick={() => {
	st.s7 = 0;
	st.s0 = 0;
	st.s7 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s4 = 1;
}}>2</button>
<button id="b3" onclick={() => {
	st.s1 = null;
	st.s4 = 1;
	st.s4 = null;
}}>3</button>
<button id="b4" onclick={() => {
	st.s1 = 0;
	st.s1 = null;
	st.s3 = null;
	st.s3 = 2;
	st.s4 = 0;
	st.s4 = null;
	st.s2 = 0;
	st.s2 = 1;
	st.s0 = null;
	st.s0 = 0;
}}>4</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
