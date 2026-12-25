<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	say(me, 'c1');
	$effect(() => ran(me, 'e1'));
</script>

<svelte:document onclick={() => hit(me, 'document 1')} />
<svelte:body onclick={() => hit(me, 'body 1')} />
<p in:intro={{ me, tag: 'p' }}>{v(me, 't2')}</p>
<u in:intro={{ me, tag: 'u' }}>{v(me, 't3')}</u>
