<svelte:options customRenderer="./a.js" />
<script>
	import { enter, handled } from './record.js';
	import C4 from './C4.svelte';
	import EnterA from './EnterA.svelte';
	import OopsA from './OopsA.svelte';
	let { children, q, p } = $props();
	enter("component C3");
</script>
{#snippet s10()}<EnterA what="snippet s10 of C3" />{#snippet s11()}<EnterA what="snippet s11 of C3" /><box>z<C4 /></box><svelte:boundary failed={children} onerror={handled("b1")}>yy<C4><EnterA what="snippet children of C3" />t</C4><OopsA message="m9" /></svelte:boundary>{#each Array(2)}<C4 p={children} q={children}><EnterA what="snippet children of C3" />t</C4><C4 p={children} q={0}><EnterA what="snippet children of C3" />t</C4><C4 p={q} q={children} />{/each}{/snippet}<C4 />{/snippet}<svelte:boundary onerror={handled("b2")}><svelte:boundary><C4 q={children}><EnterA what="snippet children of C3" />{@render s10?.()}</C4></svelte:boundary></svelte:boundary><C4 q={q}><EnterA what="snippet children of C3" />{#snippet s12()}<EnterA what="snippet s12 of C3" /><C4 q={q} />{/snippet}<C4 p={p} /></C4>
