<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	const me = current();
	say(me, 'c2');
</script>

<i>{v(me, 't3')}</i>
{#if v(me, 0) === 0}
	<i>{v(me, 't4')}</i>
	<C2 />
	<C3 />
{:else}
	<q>{v(me, 't9')}</q>
	<svelte:boundary>
		<b>{v(me, 't10')}</b>
		{#snippet failed()}<em>failed</em>{/snippet}
	</svelte:boundary>
{/if}
