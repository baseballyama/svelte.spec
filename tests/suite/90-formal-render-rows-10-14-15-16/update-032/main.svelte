<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":2,"s0":0,"s3":0,"s4":0,"s2":0,"s5":0});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s2 = null;
	st.s3 = null;
	st.s1 = 1;
	st.s0 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s5 = 0;
	st.s5 = null;
	st.s0 = 0;
}}>2</button>
<button id="b3" onclick={() => {
	st.s0 = null;
	st.s0 = 0;
	st.s1 = null;
	st.s1 = 1;
	st.s3 = 0;
}}>3</button>
<button id="b4" onclick={() => {
	st.s2 = 0;
	st.s2 = null;
	st.s1 = 2;
	st.s5 = 0;
	st.s5 = null;
}}>4</button>
<button id="b5" onclick={() => {
	st.s0 = null;
	st.s0 = 0;
	st.s1 = null;
	st.s2 = null;
	st.s2 = 1;
}}>5</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
