<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s2":2,"s1":0,"s0":0,"s4":0,"s3":null,"s5":null});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder });
	});
</script>

<button id="b1" onclick={() => {
	st.s0 = null;
	st.s2 = 0;
	st.s5 = 0;
	st.s3 = null;
	st.s3 = 2;
	st.s1 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s5 = null;
	st.s0 = 0;
}}>2</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
