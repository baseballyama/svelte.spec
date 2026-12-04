<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s0":null,"s2":1,"s3":2,"s1":1});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s1 = null;
	st.s0 = 1;
	st.s1 = 1;
}}>1</button>
<button id="b2" onclick={() => {
	st.s1 = 0;
	st.s0 = 1;
	st.s0 = null;
	st.s3 = 0;
}}>2</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
