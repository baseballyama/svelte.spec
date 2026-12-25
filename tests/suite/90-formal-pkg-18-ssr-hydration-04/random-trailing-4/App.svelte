<script>
	import { begin, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = begin();
	say(me, 'root');
	$effect(() => ran(me, 'e0'));
</script>

<svelte:document onclick={() => hit(me, 'document 0')} />
<svelte:body onclick={() => hit(me, 'body 0')} />
<q>{v(me, 't1')}</q>
<q in:intro={{ me, tag: 'q' }}>{read(me, 'a')}</q>
<div>
	<q>{v(me, 't2')}</q>
	<div>
		<b>{read(me, 'a')}</b>
		<div>
			<u>{read(me, 'b')}</u>
			<p in:intro={{ me, tag: 'p' }}>{v(me, 't3')}</p>
			<i in:intro|global={{ me, tag: 'i' }}>{v(me, 't4')}</i>
			<q in:intro={{ me, tag: 'q' }}>{v(me, 't5')}</q>
		</div>
		<div>
			<i in:intro|global={{ me, tag: 'i' }}>{read(me, 'a')}</i>
			<b>{v(me, 't6')}</b>
		</div>
	</div>
</div>
<h4 in:intro={{ me, tag: 'h4' }}>{v(me, 'end')}</h4>
