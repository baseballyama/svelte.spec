<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	say(me, 'c3');
</script>

<b>{v(me, 't4')}</b>
{#if v(me, 1) === 0}
	<b in:intro|global={{ me, tag: 'b' }}>{v(me, 't5')}</b>
	<u>{v(me, 't6')}</u>
	<p>{v(me, 't7')}</p>
	<i>{read(me, 'b')}</i>
{:else}
	<u in:intro={{ me, tag: 'u' }}>{v(me, 't8')}</u>
	<p in:intro={{ me, tag: 'p' }}>{read(me, 'a')}</p>
	<b in:intro={{ me, tag: 'b' }}>{v(me, 't9')}</b>
	<b>{v(me, 't10')}</b>
{/if}
