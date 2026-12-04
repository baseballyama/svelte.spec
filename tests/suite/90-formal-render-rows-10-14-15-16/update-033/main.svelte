<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":2,"s3":0,"s4":0,"s2":0,"s6":0,"s5":null,"s7":0,"s9":1,"s10":0,"s11":0,"s8":1,"s0":2,"s13":0,"s14":2,"s15":0,"s12":2,"s16":1});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s12 = 1;
	st.s12 = 2;
}}>1</button>
<button id="b2" onclick={() => {
	st.s7 = null;
	st.s11 = 1;
	st.s0 = 0;
	st.s8 = 2;
	st.s9 = 2;
}}>2</button>
<button id="b3" onclick={() => {
	st.s3 = 0;
	st.s3 = null;
	st.s0 = 2;
}}>3</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
