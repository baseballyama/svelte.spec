<script>
	import { enter } from './record.js';
	import EnterDom from './EnterDom.svelte';
	let { children, q, p } = $props();
	enter("component C4");
</script>
<cell>{#snippet s5()}<EnterDom what="snippet s5 of C4" />{#snippet s6()}<EnterDom what="snippet s6 of C4" />{@render children?.()}z{/snippet}{@render children?.()}{/snippet}{@render s5?.()}y<row>{#snippet s7()}<EnterDom what="snippet s7 of C4" />{@render q?.()}y{/snippet}<row>{@render s7?.()}y{@render children?.()}</row></row></cell>{@render p?.()}z
