<script>
	import { called, fail, handler } from './lib.js';
</script>

<svelte:boundary>{#snippet s1_0(v118, v119)}<i>b {v118} {called(v119)}</i>{/snippet}<svelte:boundary onerror={handler('h')} failed={s1_0}><svelte:boundary onerror={handler('h')}>{fail('sync')}{#snippet failed(v116, v117)}<i>c {v116} {called(v117)}</i>{/snippet}</svelte:boundary></svelte:boundary>{#snippet failed(v120, v121)}<i>a {v120} {called(v121)}</i>{/snippet}</svelte:boundary>
