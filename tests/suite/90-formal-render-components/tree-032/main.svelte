<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s2":0,"s3":0,"s1":1,"s5":0,"s4":0,"s0":1,"s6":0,"s7":0,"s9":1,"s8":1});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s7 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s7 = 0;
	st.s8 = 1;
}}>2</button>
<button id="b3" onclick={() => {
	st.s0 = 0;
	st.s6 = null;
	st.s7 = 1;
}}>3</button>
<button id="b4" onclick={() => {
	st.s1 = 0;
}}>4</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
