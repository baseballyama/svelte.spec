<script>
	import { begin, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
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
{:else}
	<q>{v(me, 'else')}</q>
{/if}
{#each items(me, ['x', 'y'], [0]) as item (item.key)}
	<li>{item.t}</li>
{/each}
<h4 in:intro={{ me, tag: 'h4' }}>{v(me, 'end')}</h4>
