<script>
	import { begin, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	const me = begin();
	say(me, 'root');
	$effect(() => ran(me, 'e0'));
</script>

<svelte:document onclick={() => hit(me, 'document 0')} />
<p in:intro|global={{ me, tag: 'p' }}>{read(me, 'b')}</p>
<svelte:boundary>
	<i>{v(me, 't1')}</i>
	<div>
		<q>{read(me, 'a')}</q>
		<u>{v(me, 't2')}</u>
		<svelte:boundary>
			<u>{read(me, 'b')}</u>
			<u in:intro|global={{ me, tag: 'u' }}>{v(me, 't3')}</u>
			<C1 />
			{#snippet failed()}<em>failed</em>{/snippet}
		</svelte:boundary>
		<C2 />
	</div>
	{#snippet failed()}<em>failed</em>{/snippet}
</svelte:boundary>
<h4 in:intro={{ me, tag: 'h4' }}>{v(me, 'end')}</h4>
