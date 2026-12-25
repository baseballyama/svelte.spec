<script>
	import { begin, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	const me = begin();
	say(me, 'root');
	$effect(() => ran(me, 'e0'));
</script>

<svelte:body onclick={() => hit(me, 'body 0')} />
<b>{v(me, 't1')}</b>
<svelte:boundary>
	<u>{v(me, 't2')}</u>
	<C1 />
	<C2 />
	{#snippet failed()}<em>failed</em>{/snippet}
</svelte:boundary>
<h4 in:intro={{ me, tag: 'h4' }}>{v(me, 'end')}</h4>
