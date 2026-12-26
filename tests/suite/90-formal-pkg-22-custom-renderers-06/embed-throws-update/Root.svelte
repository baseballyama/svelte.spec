<script>
	import { enter } from './record.js';
	import X from './X.svelte';
	import { state } from './state.svelte.js';
	enter("component Root");
</script>
<X />{#if state.later}<X />{/if}
