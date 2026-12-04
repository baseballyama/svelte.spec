<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":0,"s2":0,"s0":0,"s3":0,"s5":null,"s4":0,"s6":0});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s4 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s4 = 0;
}}>2</button>
<button id="b3" onclick={() => {
	st.s3 = null;
	st.s1 = null;
	st.s6 = null;
}}>3</button>
<button id="b4" onclick={() => {
	st.s4 = 0;
	st.s4 = null;
}}>4</button>
<button id="b5" onclick={() => {
	st.s4 = null;
	st.s0 = 0;
	st.s4 = 0;
	st.s1 = 0;
	st.s0 = null;
}}>5</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
