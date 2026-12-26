<script>
	import Page from './Page.svelte';
	import { makeLog } from './log.js';

	const s = $state({ el: undefined });
	const r = {};
	const c = $state({"sel":[0,0],"lists":[]});
	const { log, call, entries } = makeLog();
	export const ctx = { s, r, c, log, call, entries };
</script>

{#if c.sel[0] !== null}
	<Page {ctx}></Page>
{/if}
