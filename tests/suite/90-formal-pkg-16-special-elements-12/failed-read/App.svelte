<script>
	import { f, handler, number, plain, source, str } from './lib.svelte.js';
	import Effect from './Effect.svelte';
</script>

{#snippet s1_0(error, reset)}<i>no {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h1', { set: { x: '1' } })} failed={plain.x === '1' ? s1_0 : false}>{#if true}{f('t1', source.a, '1')}{/if}</svelte:boundary>{#snippet s2_0(error, reset)}<i>no {str(error)}, reset {number(reset)}</i>{/snippet}{#snippet s2_1(error, reset)}<i>second {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h2', { set: { x: '2' } })} failed={plain.x === '2' ? s2_0 : s2_1}>{#if true}{f('t2', source.b, '1')}{/if}</svelte:boundary>{#snippet s3_0(error, reset)}<i>third {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h3')} failed={plain.y === '1' ? false : s3_0}><Effect f={() => f('t3', source.c, '1')} /></svelte:boundary>{#snippet s4_0(error, reset)}<i>fourth {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h4')} failed={plain.y === '1' ? s4_0 : false}>{#if true}{f('t4', source.b, '2')}{/if}</svelte:boundary>
