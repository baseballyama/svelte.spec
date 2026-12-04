<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s0":null,"s2":0,"s1":0,"s5":null,"s6":0,"s4":2,"s7":null,"s3":2});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder });
	});
</script>

<button id="b1" onclick={() => {
	st.s0 = 0;
	st.s3 = 2;
	st.s3 = null;
	st.s1 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s3 = 2;
	st.s0 = 2;
	st.s3 = 0;
}}>2</button>
<button id="b3" onclick={() => {
	st.s0 = 1;
	st.s1 = 1;
}}>3</button>
<button id="b4" onclick={() => {
	st.s0 = 1;
	st.s0 = 0;
	st.s3 = 2;
	st.s3 = 0;
	st.s2 = 1;
	st.s2 = null;
	st.s1 = 0;
	st.s1 = null;
}}>4</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
