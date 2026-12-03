<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":null,"s0":0,"s3":1,"s4":0,"s2":2});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder, context: new Map([]) });
	});
</script>

<button id="b1" onclick={() => {
	st.s2 = 2;
}}>1</button>
<button id="b2" onclick={() => {
	st.s1 = null;
	st.s2 = 2;
	st.s4 = null;
}}>2</button>
<button id="b3" onclick={() => {
	st.s0 = null;
	st.s1 = 0;
	st.s2 = 0;
}}>3</button>
<button id="b4" onclick={() => {
	st.s0 = 0;
}}>4</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
