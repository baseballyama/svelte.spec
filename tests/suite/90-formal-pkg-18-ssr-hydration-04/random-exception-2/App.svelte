<script>
	import { begin, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C1 from './C1.svelte';
	const me = begin();
	say(me, 'root');
</script>

<i>{read(me, 'b')}</i>
<C1 />
<u>{read(me, 'b')}</u>
<h4 in:intro={{ me, tag: 'h4' }}>{v(me, 'end')}</h4>
