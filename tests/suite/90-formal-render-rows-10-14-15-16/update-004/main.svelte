<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s1":2,"s0":2});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s0 = 1;
	st.s1 = 0;
	st.s1 = 2;
}}>1</button>
<button id="b2" onclick={() => {
	st.s0 = 2;
	st.s0 = null;
	st.s1 = null;
	st.s1 = 2;
}}>2</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
