<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	$effect(() => ran(me, 'later'));
</script>

<svelte:window onclick={() => hit(me, 'later window')} />
<b>{read(me, 'a')}</b>
