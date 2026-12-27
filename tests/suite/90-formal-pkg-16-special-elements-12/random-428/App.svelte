<script>
	import { f, is, source } from './lib.svelte.js';
	import Pre from './Pre.svelte';
	import Effect from './Effect.svelte';
</script>

{#if is(source.a, '1')}<u>l0<b>{#if true}{f('t1', source.b, '2')}{/if}</b></u><s>{#if true}{f('t2', source.b)}{/if}</s><Pre f={() => f('p3', source.b)} />{/if}<Effect f={() => f('e4', source.a)} /><Effect f={() => f('e5', source.c)} />
