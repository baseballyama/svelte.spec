<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s2":null,"s3":1,"s1":0,"s5":0,"s4":null,"s7":0,"s6":0,"s0":1,"s8":0,"s9":0});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s0 = 0;
	st.s3 = 1;
	st.s8 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s3 = 0;
}}>2</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
