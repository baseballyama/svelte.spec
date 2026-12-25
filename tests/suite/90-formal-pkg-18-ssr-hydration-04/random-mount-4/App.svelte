<script>
	import { begin, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	const me = begin();
	say(me, 'root');
	$effect(() => ran(me, 'e0'));
</script>

<svelte:window onclick={() => hit(me, 'window 0')} />
<svelte:body onclick={() => hit(me, 'body 0')} />
<u>{v(me, 't1')}</u>
<b>{read(me, 'a')}</b>
<C1 />
<svelte:boundary>
	<p in:intro={{ me, tag: 'p' }}>{v(me, 't2')}</p>
	<C2 />
	<div>
		<p>{v(me, 't10')}</p>
	</div>
	{#snippet failed()}<em>failed</em>{/snippet}
</svelte:boundary>
<h4 in:intro={{ me, tag: 'h4' }}>{v(me, 'end')}</h4>
