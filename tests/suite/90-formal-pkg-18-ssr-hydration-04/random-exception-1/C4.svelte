<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	say(me, 'c7');
	$effect(() => ran(me, 'e7'));
</script>

<u>{read(me, 'b')}</u>
<svelte:boundary>
	<q in:intro|global={{ me, tag: 'q' }}>{v(me, 't8')}</q>
	{#snippet failed()}<em>failed</em>{/snippet}
</svelte:boundary>
