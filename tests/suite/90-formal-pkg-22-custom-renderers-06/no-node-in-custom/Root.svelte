<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import Dom from './Dom.svelte';
	import X from './X.svelte';
	import { state } from './state.svelte.js';
	let { nothing } = $props();
	enter("component Root");
</script>
<box>1<Dom />2</box><X />{@render nothing?.()}{#each Array(2)}<Dom />{/each}{#if state.later}<Dom />{/if}
