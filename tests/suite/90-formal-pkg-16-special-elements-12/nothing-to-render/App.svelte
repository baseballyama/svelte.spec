<script>
	import { f, handler, number, plain, source, str } from './lib.svelte.js';
	import Effect from './Effect.svelte';
</script>

{#snippet s1_0(error, reset)}<i>outer {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('outer')} failed={s1_0}><p>p</p><svelte:boundary onerror={handler('h1')} failed={false}><b>{#if true}{f('t1', source.a, '1')}{/if}</b><Effect f={() => f('e1', source.a)} /></svelte:boundary><q>{#if true}{f('q', source.a)}{/if}</q>{#snippet s3_0(error, reset)}<i>no {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h2')} failed={plain.x === '1' ? s3_0 : false}><Effect f={() => f('e2', source.a, '1')} /><u></u></svelte:boundary></svelte:boundary>
