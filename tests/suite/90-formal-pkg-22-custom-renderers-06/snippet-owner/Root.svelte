<script>
	import { enter } from './record.js';
	import A from './A.svelte';
	import EnterDom from './EnterDom.svelte';
	import Pass from './Pass.svelte';
	enter("component Root");
</script>
{#snippet s()}<EnterDom what="snippet s of Root" /><p>root</p><A />{/snippet}<Pass s={s} /><Pass s={s}><EnterDom what="snippet children of Root" /><b>children</b></Pass>{@render s?.()}
