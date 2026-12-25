<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C4 from './C4.svelte';
	const me = current();
	$effect(() => ran(me, 'gone'));
</script>

<svelte:window onclick={() => hit(me, 'gone')} />
<u in:intro|global={{ me, tag: 'u' }}>{read(me, 'a')}</u>
<C4 />
