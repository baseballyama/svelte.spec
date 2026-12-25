<script>
	import { begin, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C1 from './C1.svelte';
	const me = begin();
	say(me, 'root');
</script>

<svelte:document onclick={() => hit(me, 'document 0')} />
<svelte:body onclick={() => hit(me, 'body 0')} />
<b>{read(me, 'b')}</b>
<div>
	<u in:intro|global={{ me, tag: 'u' }}>{v(me, 't1')}</u>
	<C1 />
</div>
<h4 in:intro={{ me, tag: 'h4' }}>{v(me, 'end')}</h4>
