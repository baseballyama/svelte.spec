<script>
	import { called, fail, handler } from './lib.js';
</script>

<svelte:boundary><svelte:boundary onerror={handler('h')}><svelte:boundary>{fail('a')}{#snippet failed(v179, v180)}gone{v179}{fail('in snippet')}{/snippet}</svelte:boundary></svelte:boundary>{#snippet failed(v183, v184)}<i>A {v183} {called(v184)}</i>{/snippet}</svelte:boundary><svelte:boundary><svelte:boundary failed={'junk'}>{fail('b')}</svelte:boundary>{#snippet failed(v187, v188)}<i>B {v187} {called(v188)}</i>{/snippet}</svelte:boundary><svelte:boundary><svelte:boundary>{fail('c')}{#snippet failed(v189, v190)}<svelte:boundary>{fail('second')}{#snippet failed(v191, v192)}{fail('third')}{/snippet}</svelte:boundary>{/snippet}</svelte:boundary>{#snippet failed(v193, v194)}<i>C {v193} {called(v194)}</i>{/snippet}</svelte:boundary>
