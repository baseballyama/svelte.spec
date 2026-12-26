<script>
	import { enter, handled } from './record.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import EnterDom from './EnterDom.svelte';
	let { q, p, children } = $props();
	enter("component C2");
</script>
<C4 q={q}><EnterDom what="snippet children of C2" /><C3 p={q} q={p}><EnterDom what="snippet children of C2" /><C3 p={q}><EnterDom what="snippet children of C2" /><C4 p={p} /><C3 q={children} /></C3></C3></C4><C4 q={p}><EnterDom what="snippet children of C2" />{#snippet s7()}<EnterDom what="snippet s7 of C2" />{#snippet s8()}<EnterDom what="snippet s8 of C2" /><C3 p={children} q={children} /><C3 />{/snippet}<row><C4><EnterDom what="snippet children of C2" />t</C4></row>{@render p?.()}{/snippet}<cell>{#snippet s9()}<EnterDom what="snippet s9 of C2" />{@render s7?.()}{/snippet}<C4 q={children}><EnterDom what="snippet children of C2" /><C4 q={s7}><EnterDom what="snippet children of C2" />t</C4>z</C4><svelte:boundary onerror={handled("b0")}><C3 p={(s9 ?? s9)}><EnterDom what="snippet children of C2" />t</C3></svelte:boundary>{@render s9?.()}</cell><C3><EnterDom what="snippet children of C2" /><C4 /></C3>{@render q?.()}</C4>
