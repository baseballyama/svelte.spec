<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	say(me, 'c8');
	$effect(() => ran(me, 'e8'));
</script>

<svelte:document onclick={() => hit(me, 'document 8')} />
<i>{read(me, 'a')}</i>
<b in:intro|global={{ me, tag: 'b' }}>{read(me, 'b')}</b>
