<svelte:options customRenderer="./renderer.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
	let t = $derived(state.t);
	let o = $derived(state.o);
</script>
<box a="x" b="" c='q&amp;r' d="a{v}b{w}" e="{v}{w}" f=plain g=" {v}" h="42" i="true"></box><svelte:element this={t} a="42" b="{v}-{w}" {...o}></svelte:element><box {...o} m="{w}{v}" n=""></box>
