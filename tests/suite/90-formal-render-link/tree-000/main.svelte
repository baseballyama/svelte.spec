<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s2":1,"s3":0,"s1":null,"s0":0,"s5":2,"s4":0});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s0 = 2;
	st.s1 = 0;
	st.s4 = 1;
}}>1</button>
<button id="b2" onclick={() => {
	st.s0 = null;
	st.s2 = 2;
	st.s4 = 1;
}}>2</button>
<button id="b3" onclick={() => {
	st.s0 = 0;
	st.s4 = null;
}}>3</button>
<button id="b4" onclick={() => {
	st.s1 = 1;
}}>4</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
