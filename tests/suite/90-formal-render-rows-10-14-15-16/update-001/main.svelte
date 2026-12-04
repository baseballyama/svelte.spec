<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":0,"s2":null,"s0":0,"s3":null,"s5":0,"s6":0,"s4":1,"s8":0,"s9":0,"s10":0,"s7":0});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder, context: new Map([["b",5]]) });
	});
</script>

<button id="b1" onclick={() => {
	st.s3 = 0;
	st.s8 = null;
	st.s7 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s4 = 2;
}}>2</button>
<button id="b3" onclick={() => {
	st.s4 = 2;
	st.s4 = 0;
	st.s0 = 1;
	st.s3 = null;
	st.s6 = null;
}}>3</button>
<button id="b4" onclick={() => {
	st.s2 = 0;
	st.s0 = 0;
	st.s2 = null;
	st.s5 = null;
	st.s4 = 1;
	st.s0 = null;
}}>4</button>
<button id="b5" onclick={() => {
	st.s3 = 0;
	st.s3 = null;
	st.s0 = 1;
	st.s7 = 1;
}}>5</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
