<script>
	import { setContext, mount, unmount, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s2":0,"s3":1,"s1":0,"s0":2,"s6":null,"s5":0,"s4":1});
	setContext('a', 99);
	let holder;
	let app;
	onMount(() => {
		app = mount(Root, { target: holder, context: new Map([]) });
	});
</script>

<button id="b1" onclick={() => {
	st.s1 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s4 = 0;
}}>2</button>
<button id="bend" onclick={() => unmount(app)}>end</button>
<div bind:this={holder}></div>
