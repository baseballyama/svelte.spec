<script>
	import { called, fail, handler, promise } from './lib.js';
</script>

<svelte:boundary>{#snippet s1_0(v124, v125)}<i>b {v124} {called(v125)}</i>{/snippet}<svelte:boundary onerror={handler('h')} failed={s1_0}><svelte:boundary onerror={handler('h')}>{#if await promise('x', true, 'x')}{fail('late')}{/if}{#snippet failed(v122, v123)}<i>c {v122} {called(v123)}</i>{/snippet}</svelte:boundary></svelte:boundary>{#snippet failed(v126, v127)}<i>a {v126} {called(v127)}</i>{/snippet}</svelte:boundary>
