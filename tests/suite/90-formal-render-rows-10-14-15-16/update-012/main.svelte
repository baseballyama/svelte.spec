<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s2":null,"s3":0,"s4":1,"s1":2,"s5":1,"s6":2,"s0":null,"s8":2,"s7":null});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s7 = null;
	st.s7 = 0;
	st.s0 = 1;
	st.s0 = 0;
}}>1</button>
<button id="b2" onclick={() => {
	st.s0 = 2;
	st.s4 = 0;
	st.s7 = null;
	st.s2 = null;
	st.s8 = 0;
	st.s8 = null;
}}>2</button>
<button id="b3" onclick={() => {
	st.s7 = 0;
	st.s6 = 2;
	st.s6 = 0;
	st.s0 = 2;
	st.s0 = 1;
}}>3</button>
<button id="b4" onclick={() => {
	st.s0 = null;
	st.s5 = 0;
	st.s7 = 0;
	st.s7 = null;
	st.s8 = 0;
	st.s3 = null;
	st.s3 = 1;
}}>4</button>
<button id="b5" onclick={() => {
	st.s7 = null;
}}>5</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
