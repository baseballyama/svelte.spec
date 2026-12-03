<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s2":0,"s1":0,"s4":1,"s3":null,"s0":1});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder, context: new Map([]) });
	});
</script>

<button id="b1" onclick={() => {
	st.s1 = 0;
	st.s3 = 0;
	st.s4 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s0 = 0;
	st.s1 = 1;
}}>2</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
