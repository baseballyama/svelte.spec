<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C2 from './C2.svelte';
	const me = current();
	say(me, 'c2');
</script>

<svelte:document onclick={() => hit(me, 'document 2')} />
<p>{read(me, 'a')}</p>
<div>
	<p in:intro|global={{ me, tag: 'p' }}>{v(me, 't3')}</p>
	<C2 />
	<q in:intro={{ me, tag: 'q' }}>{v(me, 't4')}</q>
	<svelte:boundary>
		<q in:intro={{ me, tag: 'q' }}>{read(me, 'a')}</q>
		<q in:intro={{ me, tag: 'q' }}>{v(me, 't5')}</q>
		<i>{v(me, 't6')}</i>
		<p>{v(me, 't7')}</p>
		{#snippet failed()}<em>failed</em>{/snippet}
	</svelte:boundary>
</div>
