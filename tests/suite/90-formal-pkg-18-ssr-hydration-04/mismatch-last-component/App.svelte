<script>
	import { begin, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C1 from './C1.svelte';
	const me = begin();
	say(me, 'root');
</script>

<svelte:window onclick={() => hit(me, 'root')} />
<p>{v(me, 'x')}</p>
<C1 />
