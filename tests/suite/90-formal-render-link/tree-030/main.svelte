<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":0,"s0":1,"s4":null,"s5":0,"s3":0,"s6":1,"s2":1,"s9":1,"s10":2,"s8":1,"s12":1,"s11":0,"s7":0});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s6 = 1;
	st.s7 = 0;
}}>1</button>
<button id="b2" onclick={() => {
	st.s7 = null;
}}>2</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
