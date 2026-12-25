<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let c = $derived(state.c);
</script>
<box class={c}></box><box class="a {c}"></box><box class="{c}"></box><box class={["x", c, { y: v }]}></box><box class></box><box class=" p  q "></box><svelte:element this={"dyn"} class={c}></svelte:element>
