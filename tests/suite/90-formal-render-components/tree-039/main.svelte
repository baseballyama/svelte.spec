<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s2":0,"s3":null,"s1":null,"s4":2,"s0":0,"s6":null,"s7":0,"s5":0,"s10":0,"s11":null,"s9":0,"s13":null,"s14":1,"s15":0,"s12":0,"s16":1,"s8":null});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder, context: new Map([]) });
	});
</script>

<button id="b1" onclick={() => {
	st.s0 = 0;
	st.s1 = 2;
	st.s6 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s0 = 0;
	st.s6 = 1;
	st.s8 = null;
}}>2</button>
<button id="b3" onclick={() => {
	st.s0 = null;
}}>3</button>
<button id="b4" onclick={() => {
	st.s6 = null;
	st.s9 = 1;
}}>4</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
