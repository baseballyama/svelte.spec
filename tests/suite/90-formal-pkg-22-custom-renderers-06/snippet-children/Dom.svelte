<script>
	import { enter } from './record.js';
	import { state } from './state.svelte.js';
	let { children, named } = $props();
	enter("component Dom");
</script>
<p>{@render children?.()}</p>{@render named?.()}{#if state.later}<q>{@render children?.()}</q>{/if}
