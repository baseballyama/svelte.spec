<script>
	import { begin, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = begin();
	say(me, 'root');
	boom(me, [0], 'boom');
</script>

<svelte:window onclick={() => hit(me, 'window')} />
<p in:intro={{ me, tag: 'p' }}>{read(me, 'a')}</p>
