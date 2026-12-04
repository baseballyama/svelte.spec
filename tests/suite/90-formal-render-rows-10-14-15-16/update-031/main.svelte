<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":0,"s0":0,"s4":null,"s3":0,"s5":0,"s2":1,"s6":1});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s1 = null;
	st.s6 = 0;
	st.s6 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s6 = 1;
	st.s6 = 0;
	st.s2 = null;
	st.s1 = 0;
	st.s0 = null;
}}>2</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
