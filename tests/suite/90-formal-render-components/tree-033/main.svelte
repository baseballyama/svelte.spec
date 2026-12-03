<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":1,"s0":0,"s4":0,"s5":0,"s3":0,"s2":0,"s6":null});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s2 = 1;
	st.s6 = 1;
}}>1</button>
<button id="b2" onclick={() => {
	st.s0 = null;
	st.s3 = 1;
	st.s6 = 2;
}}>2</button>
<button id="b3" onclick={() => {
	st.s3 = 0;
	st.s5 = 1;
	st.s6 = 2;
}}>3</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
