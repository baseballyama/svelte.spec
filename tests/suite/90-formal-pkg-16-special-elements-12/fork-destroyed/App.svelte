<script>
	import { f, handler, is, number, source, str } from './lib.svelte.js';
</script>

{#if is(source.c, '0')}<p>p</p>{#snippet s1_0(error, reset)}<i>one {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h1')} failed={s1_0}>{#if is(source.a, '1')}{#if true}{f('t1', source.a, '1')}{/if}{/if}</svelte:boundary>{/if}<svelte:boundary onerror={handler('h2')} failed={false}><b>b</b>{#if is(source.a, '1', '1')}no{/if}</svelte:boundary>
