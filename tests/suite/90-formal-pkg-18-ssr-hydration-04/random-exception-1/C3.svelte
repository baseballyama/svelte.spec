<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	say(me, 'c2');
	$effect(() => ran(me, 'e2'));
</script>

<svelte:window onclick={() => hit(me, 'window 2')} />
<b in:intro={{ me, tag: 'b' }}>{read(me, 'b')}</b>
<i in:intro|global={{ me, tag: 'i' }}>{read(me, 'b')}</i>
<p>{v(me, 't3')}</p>
<b>{v(me, 't4')}</b>
