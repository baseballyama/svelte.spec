<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s0":0,"s1":0,"s3":null,"s5":1,"s4":null,"s2":null,"s8":0,"s7":0,"s9":1,"s6":0});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s0 = null;
	st.s2 = 1;
}}>1</button>
<button id="b2" onclick={() => {
	st.s4 = null;
	st.s5 = 0;
	st.s8 = 1;
}}>2</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
