<script>
	import { script } from './run.js';
	import { v } from './values.svelte.js';
	import C1 from './C1.svelte';
	script('root');
</script>

<div><i>i</i>{v.a}<b>{v.b}</b>{v.c}</div><C1 />{#if v.yes}{v.c}{/if}
