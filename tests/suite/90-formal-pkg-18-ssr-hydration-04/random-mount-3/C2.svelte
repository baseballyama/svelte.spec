<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	say(me, 'c5');
	$effect(() => ran(me, 'e5'));
</script>

<q>{v(me, 't6')}</q>
<b>{read(me, 'b')}</b>
<p in:intro|global={{ me, tag: 'p' }}>{read(me, 'b')}</p>
<i in:intro|global={{ me, tag: 'i' }}>{read(me, 'b')}</i>
