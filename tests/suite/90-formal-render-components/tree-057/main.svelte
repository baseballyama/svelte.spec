<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s2":0,"s1":0,"s4":null,"s3":null,"s0":0,"s6":0,"s5":null});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s0 = 1;
}}>1</button>
<button id="b2" onclick={() => {
	st.s0 = 0;
	st.s2 = 2;
	st.s5 = 0;
}}>2</button>
<button id="b3" onclick={() => {
	st.s5 = 0;
}}>3</button>
<button id="b4" onclick={() => {
	st.s6 = 1;
}}>4</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
