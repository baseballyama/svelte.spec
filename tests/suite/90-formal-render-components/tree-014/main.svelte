<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s2":null,"s3":0,"s4":1,"s1":1,"s5":0,"s0":1,"s6":1,"s7":0});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s5 = null;
	st.s6 = 0;
	st.s7 = 2;
}}>1</button>
<button id="b2" onclick={() => {
	st.s4 = 0;
}}>2</button>
<button id="b3" onclick={() => {
	st.s0 = 2;
	st.s5 = 0;
}}>3</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
