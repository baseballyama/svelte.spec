<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s2":null,"s1":0,"s4":0,"s5":0,"s3":0,"s0":1,"s6":0,"s7":1,"s8":1});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder, context: new Map([]) });
	});
</script>

<button id="b1" onclick={() => {
	st.s0 = 1;
}}>1</button>
<button id="b2" onclick={() => {
	st.s3 = null;
	st.s5 = 2;
	st.s8 = 0;
}}>2</button>
<button id="b3" onclick={() => {
	st.s0 = 1;
	st.s7 = 0;
	st.s8 = null;
}}>3</button>
<button id="b4" onclick={() => {
	st.s0 = 0;
	st.s7 = null;
}}>4</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
