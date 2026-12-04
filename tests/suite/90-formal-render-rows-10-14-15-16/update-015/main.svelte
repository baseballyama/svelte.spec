<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s2":0,"s1":2,"s3":0,"s0":1,"s5":2,"s6":0,"s4":0,"s7":0,"s9":0,"s11":2,"s10":0,"s8":0});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder, context: new Map([["b",5]]) });
	});
</script>

<button id="b1" onclick={() => {
	st.s4 = 1;
	st.s4 = 2;
	st.s5 = 2;
	st.s5 = 1;
	st.s7 = 0;
	st.s7 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s0 = null;
	st.s0 = 2;
	st.s3 = 1;
}}>2</button>
<button id="b3" onclick={() => {
	st.s9 = null;
	st.s7 = 0;
	st.s11 = 0;
	st.s9 = 0;
}}>3</button>
<button id="b4" onclick={() => {
	st.s11 = 1;
	st.s11 = 0;
}}>4</button>
<button id="b5" onclick={() => {
	st.s0 = 0;
}}>5</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
