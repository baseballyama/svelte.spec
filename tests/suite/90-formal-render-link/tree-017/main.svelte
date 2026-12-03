<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s2":1,"s1":0,"s3":1,"s4":0,"s5":null,"s0":1,"s6":0,"s7":null,"s8":0,"s11":0,"s10":0,"s12":1,"s9":2});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder });
	});
</script>

<button id="b1" onclick={() => {
	st.s4 = null;
	st.s8 = null;
	st.s10 = 1;
}}>1</button>
<button id="b2" onclick={() => {
	st.s7 = null;
	st.s8 = 0;
}}>2</button>
<button id="b3" onclick={() => {
	st.s6 = null;
}}>3</button>
<button id="b4" onclick={() => {
	st.s7 = 1;
}}>4</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
