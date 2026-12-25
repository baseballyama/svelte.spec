<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	say(me, 'handled');
	boom(me, [0], 'handled');
</script>

<s>{v(me, 'never')}</s>
