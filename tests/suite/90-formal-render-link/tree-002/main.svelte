<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":1,"s2":0,"s0":1,"s4":1,"s3":1,"s7":1,"s6":0,"s5":1});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s1 = 0;
	st.s3 = 0;
	st.s6 = 1;
}}>1</button>
<button id="b2" onclick={() => {
	st.s2 = null;
	st.s3 = 1;
}}>2</button>
<button id="b3" onclick={() => {
	st.s3 = 0;
	st.s4 = null;
	st.s7 = 0;
}}>3</button>
<button id="b4" onclick={() => {
	st.s4 = 0;
	st.s5 = 0;
}}>4</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
