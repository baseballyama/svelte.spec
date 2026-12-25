<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	say(me, 'boom');
	boom(me, [0, 1], 'boom');
</script>

<s>{v(me, 'never')}</s>
