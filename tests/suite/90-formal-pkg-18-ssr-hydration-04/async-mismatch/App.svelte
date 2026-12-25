<script>
	import { begin, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C1 from './C1.svelte';
	const me = begin();
	say(me, 'root');
</script>

<p>{read(me, 'a')}</p>
{#if await Promise.resolve(true)}
	<i>{read(me, 'b')}</i>
	{#if v(me, 0) === 0}
		<C1 />
	{:else}
	{/if}
{/if}
<h4>{v(me, 'end')}</h4>
