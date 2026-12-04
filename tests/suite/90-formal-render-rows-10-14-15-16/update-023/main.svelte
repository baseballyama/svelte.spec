<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s0":0,"s2":null,"s1":null,"s5":0,"s6":1,"s4":1,"s8":null,"s9":0,"s7":0,"s10":1,"s11":0,"s12":0,"s14":0,"s13":0,"s3":1});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s11 = null;
	st.s0 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s8 = 0;
	st.s8 = null;
	st.s11 = 0;
	st.s11 = null;
	st.s1 = 0;
	st.s1 = null;
}}>2</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
