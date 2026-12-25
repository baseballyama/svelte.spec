<script>
	import { begin, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	const me = begin();
	say(me, 'root');
</script>

<svelte:window onclick={() => hit(me, 'window 0')} />
<svelte:document onclick={() => hit(me, 'document 0')} />
<p>{read(me, 'a')}</p>
<C1 />
{#if v(me, 1) === 0}
	<b>{read(me, 'a')}</b>
	<C2 />
	<p>{v(me, 't5')}</p>
{:else}
	<u>{v(me, 't6')}</u>
	<C4 />
{/if}
<h4 in:intro={{ me, tag: 'h4' }}>{v(me, 'end')}</h4>
