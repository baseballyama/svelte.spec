<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	const me = current();
	say(me, 'c1');
	$effect(() => ran(me, 'e1'));
</script>

<b>{read(me, 'a')}</b>
<C2 />
<svelte:boundary>
	<q>{v(me, 't2')}</q>
	<svelte:boundary>
		<p in:intro|global={{ me, tag: 'p' }}>{v(me, 't3')}</p>
		<i in:intro|global={{ me, tag: 'i' }}>{read(me, 'b')}</i>
		<p in:intro={{ me, tag: 'p' }}>{v(me, 't4')}</p>
		<b in:intro|global={{ me, tag: 'b' }}>{v(me, 't5')}</b>
		<C3 />
		{#snippet failed()}<em>failed</em>{/snippet}
	</svelte:boundary>
	<C4 />
	{#snippet failed()}<em>failed</em>{/snippet}
</svelte:boundary>
<div>
	<u>{read(me, 'b')}</u>
	<C5 />
</div>
