<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	say(me, 'child');
</script>

<svelte:window onclick={() => hit(me, 'child')} />
<u>{read(me, 'a')}</u>
