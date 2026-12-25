<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	say(me, 'c5');
</script>

<svelte:window onclick={() => hit(me, 'window 5')} />
<svelte:body onclick={() => hit(me, 'body 5')} />
<q>{read(me, 'b')}</q>
<p>{v(me, 't6')}</p>
<u>{read(me, 'a')}</u>
<u>{v(me, 't7')}</u>
