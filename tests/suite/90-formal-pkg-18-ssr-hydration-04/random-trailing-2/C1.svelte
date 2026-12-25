<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	const me = current();
	say(me, 'c2');
	$effect(() => ran(me, 'e2'));
</script>

<svelte:body onclick={() => hit(me, 'body 2')} />
<i>{v(me, 't3')}</i>
<svelte:boundary>
	<p>{read(me, 'b')}</p>
	{#if v(me, 0, [1]) === 0}
		<q>{read(me, 'b')}</q>
		<q>{read(me, 'a')}</q>
		<p>{v(me, 't4')}</p>
	{:else}
		<i>{read(me, 'b')}</i>
		<u in:intro={{ me, tag: 'u' }}>{read(me, 'a')}</u>
		<i in:intro={{ me, tag: 'i' }}>{v(me, 't5')}</i>
		<q in:intro={{ me, tag: 'q' }}>{v(me, 't6')}</q>
	{/if}
	<C2 />
	<C3 />
	{#snippet failed()}<em>failed</em>{/snippet}
</svelte:boundary>
