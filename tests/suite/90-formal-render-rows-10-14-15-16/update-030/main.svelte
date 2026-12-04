<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":null,"s2":0,"s3":null,"s5":0,"s4":null,"s0":0});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder, context: new Map([]) });
	});
</script>

<button id="b1" onclick={() => {
	st.s1 = null;
	st.s1 = 0;
}}>1</button>
<button id="b2" onclick={() => {
	st.s2 = 1;
	st.s1 = null;
	st.s0 = 1;
}}>2</button>
<button id="b3" onclick={() => {
	st.s0 = 0;
	st.s5 = null;
	st.s3 = 0;
	st.s0 = 1;
	st.s4 = 1;
}}>3</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
