<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s2":null,"s3":0,"s1":1,"s0":0,"s5":null,"s6":0,"s8":1,"s9":0,"s10":1,"s7":2,"s11":0,"s12":1,"s4":2});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s11 = 0;
	st.s12 = 0;
	st.s11 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s4 = 1;
	st.s4 = 0;
	st.s12 = 0;
	st.s12 = 1;
	st.s11 = null;
	st.s11 = 0;
}}>2</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
