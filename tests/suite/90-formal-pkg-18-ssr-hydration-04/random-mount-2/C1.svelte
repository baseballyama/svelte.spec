<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C2 from './C2.svelte';
	const me = current();
	say(me, 'c1');
	$effect(() => ran(me, 'e1'));
</script>

<svelte:window onclick={() => hit(me, 'window 1')} />
<svelte:body onclick={() => hit(me, 'body 1')} />
<p>{read(me, 'a')}</p>
{#if v(me, 1) === 0}
	<p>{read(me, 'a')}</p>
	<div>
		<i>{v(me, 't2')}</i>
		<b in:intro={{ me, tag: 'b' }}>{v(me, 't3')}</b>
		<i in:intro|global={{ me, tag: 'i' }}>{read(me, 'b')}</i>
		<q in:intro={{ me, tag: 'q' }}>{v(me, 't4')}</q>
	</div>
	<i>{v(me, 't5')}</i>
	{#if v(me, 0, [1]) === 0}
		<q in:intro={{ me, tag: 'q' }}>{read(me, 'a')}</q>
		<u in:intro|global={{ me, tag: 'u' }}>{read(me, 'a')}</u>
	{:else}
		<u in:intro={{ me, tag: 'u' }}>{v(me, 't6')}</u>
	{/if}
{:else}
	<u>{v(me, 't7')}</u>
{/if}
<C2 />
