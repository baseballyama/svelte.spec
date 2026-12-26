<script>
	import { enter } from './record.js';
	import C4 from './C4.svelte';
	import EnterDom from './EnterDom.svelte';
	let { children, q, p } = $props();
	enter("component C3");
</script>
{#snippet s2()}<EnterDom what="snippet s2 of C3" />{#snippet s3()}<EnterDom what="snippet s3 of C3" /><cell>z</cell><C4 p={children} />{/snippet}<C4 p={children} q={s3} />{/snippet}<C4><EnterDom what="snippet children of C3" /><cell>{#if true}z<C4 p={q} />{/if}<box><C4 p={q} q={q}><EnterDom what="snippet children of C3" />t</C4>z</box>z</cell>{#key 0}{#snippet s4()}<EnterDom what="snippet s4 of C3" /><C4 p={p} q={0}><EnterDom what="snippet children of C3" />t</C4><C4 />{/snippet}<cell>{@render s4?.()}</cell><C4><EnterDom what="snippet children of C3" />x<C4 q={p} /></C4>{/key}</C4>
