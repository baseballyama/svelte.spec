<script>
	import { begin, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = begin();
	say(me, 'root');
</script>

<p>{@html v(me, 'server', ['client'])}</p>
<b>{read(me, 'a')}</b>
