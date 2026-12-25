<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	say(me, 'c7');
</script>

<svelte:document onclick={() => hit(me, 'document 7')} />
<u>{read(me, 'a')}</u>
