<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":1,"s2":2,"s3":0,"s0":1,"s4":1,"s5":2,"s6":2,"s7":0});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder, context: new Map([]) });
	});
</script>

<button id="b1" onclick={() => {
	st.s0 = 2;
	st.s4 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s0 = 1;
	st.s5 = null;
}}>2</button>
<button id="b3" onclick={() => {
	st.s3 = 0;
	st.s5 = 2;
}}>3</button>
<button id="b4" onclick={() => {
	st.s4 = 2;
	st.s6 = 0;
	st.s7 = 1;
}}>4</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
