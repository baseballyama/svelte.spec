<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import Dom from './Dom.svelte';
	import EnterA from './EnterA.svelte';
	import Mid from './Mid.svelte';
	let { children } = $props();
	enter("component Root");
</script>
<Dom /><one><Dom /></one><two>x{@render children?.()}<three><Dom />y</three></two><four>{#key 0}<Dom />{/key}</four><Mid><EnterA what="snippet children of Root" /><Dom /></Mid>
