<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":0,"s0":0,"s4":0,"s5":0,"s3":0,"s6":null,"s2":0});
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
	st.s5 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s0 = 0;
	st.s4 = 0;
	st.s5 = 0;
}}>2</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
