<script>
	import { f, handler, is, number, source, str } from './lib.svelte.js';
	import Effect from './Effect.svelte';
</script>

{#snippet s1_0(error, reset)}<i>one {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h1')} failed={s1_0}><b>{#if true}{f('t1', source.a, '1')}{/if}</b><Effect f={() => f('e1', source.b)} /></svelte:boundary><svelte:boundary onerror={handler('h2')} failed={false}><b>{#if true}{f('t2', source.a, '1')}{/if}</b></svelte:boundary>{#snippet s3_0(error, reset)}<i>three {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={null} failed={s3_0}>{#if is(source.a, '0', '1')}<u></u>{/if}</svelte:boundary><p>{#if true}{f('rest', source.a)}{/if}</p>
