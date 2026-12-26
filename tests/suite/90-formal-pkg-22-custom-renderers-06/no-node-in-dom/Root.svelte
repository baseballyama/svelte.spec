<script>
	import { enter } from './record.js';
	import X from './X.svelte';
	import { state } from './state.svelte.js';
	enter("component Root");
</script>
<p>1<X />2</p><X />{#each Array(2)}<X />{/each}{#if state.later}<X />{/if}
