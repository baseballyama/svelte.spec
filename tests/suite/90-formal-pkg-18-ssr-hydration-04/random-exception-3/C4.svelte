<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	say(me, 'h9');
	boom(me, [0, 1], 'h9');
</script>

<s>{v(me, 'never')}</s>
