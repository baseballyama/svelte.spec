<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s0":0,"s2":0,"s3":0,"s4":0,"s1":null,"s6":0,"s5":1,"s8":0,"s10":1,"s9":null,"s7":null});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s5 = 2;
}}>1</button>
<button id="b2" onclick={() => {
	st.s7 = 1;
	st.s8 = 0;
	st.s9 = 0;
}}>2</button>
<button id="b3" onclick={() => {
	st.s7 = 1;
	st.s8 = 1;
}}>3</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
