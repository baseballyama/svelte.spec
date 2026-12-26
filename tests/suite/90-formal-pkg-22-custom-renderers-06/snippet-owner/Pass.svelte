<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import End from './End.svelte';
	import EnterA from './EnterA.svelte';
	let { s, children } = $props();
	enter("component Pass");
</script>
<pass>{@render s?.()}</pass><End s={s} c={children} />{#snippet unused()}<EnterA what="snippet unused of Pass" />x{/snippet}
