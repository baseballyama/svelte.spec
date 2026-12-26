<script>
	import { enter } from './record.js';
	import A from './A.svelte';
	import Dom from './Dom.svelte';
	import { state } from './state.svelte.js';
	enter("component Root");
</script>
{#if state.one}<A /><Dom />{/if}<A />
