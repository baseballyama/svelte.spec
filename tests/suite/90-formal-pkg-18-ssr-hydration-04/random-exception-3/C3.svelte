<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	say(me, 'c6');
</script>

<svelte:window onclick={() => hit(me, 'window 6')} />
<p in:intro|global={{ me, tag: 'p' }}>{read(me, 'b')}</p>
<q>{read(me, 'a')}</q>
