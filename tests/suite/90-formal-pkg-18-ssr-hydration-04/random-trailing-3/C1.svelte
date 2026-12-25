<script>
	import { current, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	const me = current();
	say(me, 'c2');
</script>

<i>{v(me, 't3')}</i>
<C2 />
<C3 />
<C4 />
