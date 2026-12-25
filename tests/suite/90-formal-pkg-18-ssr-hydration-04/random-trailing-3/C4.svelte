<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	say(me, 'c10');
	$effect(() => ran(me, 'e10'));
</script>

<svelte:document onclick={() => hit(me, 'document 10')} />
<svelte:body onclick={() => hit(me, 'body 10')} />
<p in:intro|global={{ me, tag: 'p' }}>{v(me, 't11')}</p>
<i>{v(me, 't12')}</i>
