<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C3 from './C3.svelte';
	const me = current();
	say(me, 'c1');
</script>

<svelte:window onclick={() => hit(me, 'window 1')} />
<svelte:body onclick={() => hit(me, 'body 1')} />
<b in:intro={{ me, tag: 'b' }}>{read(me, 'a')}</b>
<C3 />
