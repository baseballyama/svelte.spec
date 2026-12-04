<script>
	import { setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import Root from './C0.svelte';

	Object.assign(st, {"show":true,"s0":0});
	setContext('a', 99);
</script>

<button id="b1" onclick={() => {
	st.s0 = null;
}}>1</button>
<button id="b2" onclick={() => {
	st.s0 = null;
	st.s0 = 0;
}}>2</button>
<button id="b3" onclick={() => {
	st.s0 = null;
}}>3</button>
<button id="b4" onclick={() => {
	st.s0 = null;
	st.s0 = 0;
}}>4</button>
<button id="bend" onclick={() => (st.show = false)}>end</button>
<div>{#if st.show}<Root />{/if}</div>
