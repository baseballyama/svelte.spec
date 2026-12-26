<script>
	import { enter } from './record.js';
	import A from './A.svelte';
	import EnterDom from './EnterDom.svelte';
	enter("component Root");
</script>
{#snippet s()}<EnterDom what="snippet s of Root" />x{/snippet}{#snippet own()}<EnterDom what="snippet own of Root" />y{/snippet}{@render own?.()}<A s={s} />
