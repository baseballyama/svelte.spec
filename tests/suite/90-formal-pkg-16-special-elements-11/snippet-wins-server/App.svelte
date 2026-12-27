<script>
	import { f, source, str } from './lib.svelte.js';
</script>

<p>{#snippet s1(error)}attribute1{/snippet}<svelte:boundary failed={s1}>{#snippet failed(error)}<i>block1 {str(error)}</i>{/snippet}{#if true}{f('t1', { boom: ['t1!'] })}{/if}</svelte:boundary></p><svelte:boundary failed={undefined}><b>x</b>{#if true}{f('t2', { boom: ['t2!'] })}{/if}{#snippet failed(error)}<i>block2 {str(error)}</i>{/snippet}</svelte:boundary>{#snippet s3(error)}attribute3{str(error)}{/snippet}<svelte:boundary failed={s3}>{#if true}{f('t3', { boom: ['t3!'] })}{/if}</svelte:boundary><svelte:boundary failed={false}>{#if true}{f('t4', {}, () => source.a)}{/if}{#snippet failed(error)}<i>block4 {str(error)}</i>{/snippet}</svelte:boundary>
