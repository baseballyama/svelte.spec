<script>
	import { f, handler, number, source, str } from './lib.svelte.js';
</script>

{#snippet s1_0(error, reset)}<i>one {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h1')} failed={s1_0}><b>{#if true}{f('t1', source.a, '1')}{/if}</b></svelte:boundary><p>p</p>{#snippet s2_0(error, reset)}<i>two {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h2')} failed={s2_0}><u>{#if true}{f('t2', source.b, '1')}{/if}</u></svelte:boundary>
