<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	say(me, 'child');
	$effect(() => ran(me, 'child'));
</script>

<svelte:window onclick={() => hit(me, 'child window')} />
<b in:intro|global={{ me, tag: 'b' }}>{read(me, 'a')}{v(me, ' ')}{read(me, 'b')}</b>
