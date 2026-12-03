<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":1,"s2":null,"s3":null,"s4":null,"s6":1,"s5":0,"s7":0,"s0":1});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder, context: new Map([]) });
	});
</script>

<button id="b1" onclick={() => {
	st.s1 = 0;
	st.s4 = 1;
	st.s5 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s5 = 0;
	st.s6 = 0;
}}>2</button>
<button id="b3" onclick={() => {
	st.s5 = null;
}}>3</button>
<button id="b4" onclick={() => {
	st.s4 = 0;
	st.s5 = 0;
	st.s6 = 1;
}}>4</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
