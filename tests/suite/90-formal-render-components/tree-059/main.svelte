<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":1,"s0":0,"s2":1,"s3":null});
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
	st.s3 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s3 = null;
}}>2</button>
<button id="b3" onclick={() => {
	st.s0 = 2;
	st.s2 = 0;
	st.s3 = 2;
}}>3</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
