<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = current();
	$effect(() => ran(me, 'inner'));
</script>

<svelte:body onclick={() => hit(me, 'inner body')} />
<u in:intro|global={{ me, tag: 'u' }}>{v(me, 'inner')}</u>
