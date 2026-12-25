<script>
	import { begin, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C4 from './C4.svelte';
	const me = begin();
	say(me, 'root');
	$effect(() => ran(me, 'e0'));
</script>

<svelte:document onclick={() => hit(me, 'document 0')} />
<i>{v(me, 't1')}</i>
<C1 />
<C4 />
<h4 in:intro={{ me, tag: 'h4' }}>{v(me, 'end')}</h4>
