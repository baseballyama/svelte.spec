<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":2,"s2":0,"s3":null,"s4":null,"s0":1,"s6":1,"s5":null,"s7":2});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s1 = null;
	st.s5 = 1;
}}>1</button>
<button id="b2" onclick={() => {
	st.s6 = 0;
	st.s7 = 0;
}}>2</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
