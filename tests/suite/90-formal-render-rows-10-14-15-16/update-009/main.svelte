<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s0":0,"s1":1,"s2":0,"s4":0,"s3":1,"s6":1,"s5":0});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder });
	});
</script>

<button id="b1" onclick={() => {
	st.s6 = null;
	st.s6 = 1;
	st.s4 = null;
	st.s2 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s4 = 0;
	st.s2 = null;
	st.s3 = null;
	st.s1 = null;
	st.s2 = 0;
	st.s4 = null;
}}>2</button>
<button id="b3" onclick={() => {
	st.s5 = 1;
	st.s5 = null;
}}>3</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
