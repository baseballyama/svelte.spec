<script>
	import { enter } from './record.js';
	import Mid from './Mid.svelte';
	import { state } from './state.svelte.js';
	enter("component Root");
</script>
<Mid /><p><Mid /></p>{#if state.later}<Mid />{/if}
