<script>
	import { f, handler, number, source, str } from './lib.svelte.js';
	import Pre from './Pre.svelte';
</script>

{#snippet s1_0(error, reset)}<i>one {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h1')} failed={s1_0}>{#if true}{f('t1', source.a, '0')}{/if}</svelte:boundary>{#snippet s2_0(error, reset)}<i>two {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h2')} failed={s2_0}><b>{#if true}{f('t2', source.a, '1')}{/if}</b><Pre f={() => f('p', source.a)} /></svelte:boundary>{#if true}{f('rest', source.a)}{/if}
