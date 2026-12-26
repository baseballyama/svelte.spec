<script>
	import { enter } from './record.js';
	import C4 from './C4.svelte';
	import EnterDom from './EnterDom.svelte';
	let { children, q, p } = $props();
	enter("component C3");
</script>
<C4><EnterDom what="snippet children of C3" />{#snippet s4()}<EnterDom what="snippet s4 of C3" />{@render children?.()}{/snippet}<row>{@render 0?.()}<box>xz{@render q?.()}</box><C4 p={children} q={q}><EnterDom what="snippet children of C3" /><C4 p={p}><EnterDom what="snippet children of C3" />t</C4></C4></row><C4 /></C4><C4><EnterDom what="snippet children of C3" />{#if true}<row>z</row><cell><C4 q={children} /><C4 q={children}><EnterDom what="snippet children of C3" />t</C4><C4><EnterDom what="snippet children of C3" />t</C4></cell>{/if}</C4>y
