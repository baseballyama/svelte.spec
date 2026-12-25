<script>
	import { begin, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	const me = begin();
	say(me, 'root');
	$effect(() => ran(me, 'e0'));
</script>

<svelte:window onclick={() => hit(me, 'window 0')} />
<svelte:document onclick={() => hit(me, 'document 0')} />
<q>{read(me, 'b')}</q>
{#if v(me, 0) === 0}
	<p>{read(me, 'a')}</p>
	<svelte:boundary>
		<b>{read(me, 'b')}</b>
		<C1 />
		<C2 />
		{#snippet failed()}<em>failed</em>{/snippet}
	</svelte:boundary>
	<svelte:boundary>
		<b in:intro={{ me, tag: 'b' }}>{v(me, 't5')}</b>
		<C3 />
		<p>{v(me, 't7')}</p>
		<svelte:boundary>
			<i>{v(me, 't8')}</i>
			{#snippet failed()}<em>failed</em>{/snippet}
		</svelte:boundary>
		<C4 />
		{#snippet failed()}<em>failed</em>{/snippet}
	</svelte:boundary>
{:else}
	<u>{v(me, 't10')}</u>
{/if}
<C5 />
<h4 in:intro={{ me, tag: 'h4' }}>{v(me, 'end')}</h4>
