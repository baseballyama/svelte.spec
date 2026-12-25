<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	say(me, 'c4');
</script>

<b in:intro={{ me, tag: 'b' }}>{read(me, 'a')}</b>
<u in:intro|global={{ me, tag: 'u' }}>{v(me, 't5')}</u>
<b in:intro|global={{ me, tag: 'b' }}>{v(me, 't6')}</b>
