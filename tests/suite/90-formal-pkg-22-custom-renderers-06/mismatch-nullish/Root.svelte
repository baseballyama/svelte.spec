<script>
	import { enter } from './record.js';
	import A from './A.svelte';
	import EnterDom from './EnterDom.svelte';
	enter("component Root");
</script>
{#snippet t()}<EnterDom what="snippet t of Root" />x{/snippet}<A s={null} t={t} />
