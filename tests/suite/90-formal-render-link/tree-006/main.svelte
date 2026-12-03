<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":0,"s2":0,"s3":0,"s4":0,"s5":null,"s0":null,"s7":null,"s8":0,"s9":0,"s6":2,"s11":0,"s12":null,"s13":0,"s10":1,"s14":0});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder });
	});
</script>

<button id="b1" onclick={() => {
	st.s9 = null;
	st.s14 = 1;
}}>1</button>
<button id="b2" onclick={() => {
	st.s6 = 1;
}}>2</button>
<button id="b3" onclick={() => {
	st.s6 = 1;
	st.s13 = 1;
}}>3</button>
<button id="b4" onclick={() => {
	st.s0 = 0;
}}>4</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
