<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	say(me, 'c3');
	$effect(() => ran(me, 'e3'));
</script>

<svelte:window onclick={() => hit(me, 'window 3')} />
<svelte:document onclick={() => hit(me, 'document 3')} />
<svelte:body onclick={() => hit(me, 'body 3')} />
<q in:intro|global={{ me, tag: 'q' }}>{read(me, 'a')}</q>
<b in:intro={{ me, tag: 'b' }}>{read(me, 'a')}</b>
<i>{v(me, 't4')}</i>
<i>{v(me, 't5')}</i>
