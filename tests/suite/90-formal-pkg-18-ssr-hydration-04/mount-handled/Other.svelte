<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	$effect(() => ran(me, 'other'));
</script>

<svelte:window onclick={() => hit(me, 'other window')} />
<svelte:body onclick={() => hit(me, 'other body')} />
<p>{read(me, 'a')}</p>
