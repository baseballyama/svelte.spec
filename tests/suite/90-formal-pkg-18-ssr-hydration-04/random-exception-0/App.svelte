<script>
	import { begin, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	const me = begin();
	say(me, 'root');
	$effect(() => ran(me, 'e0'));
</script>

<svelte:window onclick={() => hit(me, 'window 0')} />
<svelte:body onclick={() => hit(me, 'body 0')} />
<q>{v(me, 't1')}</q>
<C1 />
<div>
	<p>{v(me, 't2')}</p>
	<svelte:boundary>
		<p>{read(me, 'b')}</p>
		<C2 />
		<svelte:boundary>
			<u>{v(me, 't6')}</u>
			<q in:intro={{ me, tag: 'q' }}>{read(me, 'b')}</q>
			<C3 />
			{#snippet failed()}<em>failed</em>{/snippet}
		</svelte:boundary>
		{#snippet failed()}<em>failed</em>{/snippet}
	</svelte:boundary>
	<div>
		<u>{read(me, 'a')}</u>
	</div>
</div>
<h4 in:intro={{ me, tag: 'h4' }}>{v(me, 'end')}</h4>
