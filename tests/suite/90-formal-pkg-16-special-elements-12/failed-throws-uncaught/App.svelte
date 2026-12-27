<script>
	import { f, handler, source } from './lib.svelte.js';
</script>

<p>p</p>{#snippet s1_0(error, reset)}<i></i>{#if true}{f('u', source.b, '0')}{/if}{/snippet}<svelte:boundary onerror={handler('h')} failed={s1_0}>{#if true}{f('t', source.a, '1')}{/if}</svelte:boundary>
