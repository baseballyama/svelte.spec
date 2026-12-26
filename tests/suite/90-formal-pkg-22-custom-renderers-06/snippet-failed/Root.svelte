<script>
	import { enter } from './record.js';
	import A from './A.svelte';
	import EnterDom from './EnterDom.svelte';
	enter("component Root");
</script>
{#snippet f()}<EnterDom what="snippet f of Root" /><p>failed</p>{/snippet}<A f={f} />
