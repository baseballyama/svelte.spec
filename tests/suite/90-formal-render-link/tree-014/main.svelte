<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":0,"s2":1,"s0":1,"s5":0,"s6":0,"s4":null,"s7":null,"s3":0});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s0 = 0;
}}>1</button>
<button id="b2" onclick={() => {
	st.s1 = 0;
	st.s4 = 1;
}}>2</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
