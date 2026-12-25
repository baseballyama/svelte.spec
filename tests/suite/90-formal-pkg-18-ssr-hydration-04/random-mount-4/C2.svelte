<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	say(me, 'c3');
</script>

<p in:intro|global={{ me, tag: 'p' }}>{v(me, 't4')}</p>
{#if v(me, 0, [1]) === 0}
	<i>{v(me, 't5')}</i>
	<p>{read(me, 'a')}</p>
	<u>{v(me, 't6')}</u>
	<p>{v(me, 't7')}</p>
{:else}
	<u>{v(me, 't8')}</u>
	<q>{v(me, 't9')}</q>
{/if}
