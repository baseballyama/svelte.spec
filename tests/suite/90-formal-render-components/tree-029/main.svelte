<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":1,"s0":0,"s4":0,"s5":0,"s3":0,"s7":1,"s8":0,"s6":0,"s2":null});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s0 = null;
	st.s1 = 0;
	st.s2 = 2;
}}>1</button>
<button id="b2" onclick={() => {
	st.s0 = 0;
	st.s1 = 0;
}}>2</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
