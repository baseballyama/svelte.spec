<script>
	import { begin, boom, hit, intro, items, ran, say, v } from './h.js';
	import { misuse, read } from './state.svelte.js';
	const me = begin();
	say(me, 'root');
</script>

<svelte:window onclick={() => hit(me, 'root')} />
<p>{v(me, 'x')}</p>
<svelte:boundary>
	<u>{read(me, 'a')}</u>
	{#snippet failed()}<em>failed</em>{/snippet}
</svelte:boundary>
