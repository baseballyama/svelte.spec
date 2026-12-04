<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":2,"s2":0,"s0":1,"s4":2,"s5":0,"s6":0,"s3":0});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder, context: new Map([]) });
	});
</script>

<button id="b1" onclick={() => {
	st.s0 = 1;
	st.s0 = 0;
}}>1</button>
<button id="b2" onclick={() => {
	st.s4 = 0;
	st.s4 = 2;
}}>2</button>
<button id="b3" onclick={() => {
	st.s3 = 0;
	st.s3 = 2;
	st.s4 = 1;
	st.s0 = 2;
	st.s5 = null;
	st.s5 = 0;
	st.s2 = null;
}}>3</button>
<button id="b4" onclick={() => {
	st.s6 = 0;
	st.s1 = null;
	st.s3 = 0;
	st.s6 = null;
}}>4</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
