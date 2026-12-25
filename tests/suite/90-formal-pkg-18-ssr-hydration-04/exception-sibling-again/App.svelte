<script>
	import { begin, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	const me = begin();
	say(me, 'root');
	$effect(() => ran(me, 'root'));
</script>

<svelte:window onclick={() => hit(me, 'window')} />
<svelte:document onclick={() => hit(me, 'document')} />
<svelte:body onclick={() => hit(me, 'body')} />
<p>{v(me, 'server', ['first', 'second'])}</p>
<C1 />
{#if v(me, 0) === 0}
	<i in:intro={{ me, tag: 'i' }}>{read(me, 'a')}</i>
	<C2 />
	<svelte:boundary>
		<C3 />
		{#snippet failed()}<em>failed</em>{/snippet}
	</svelte:boundary>
{:else}
	<q>{v(me, 'else')}</q>
{/if}
<C4 />
<h4 in:intro={{ me, tag: 'h4' }}>{v(me, 'end')}</h4>
