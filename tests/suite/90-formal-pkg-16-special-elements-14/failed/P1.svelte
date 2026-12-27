<script>
	import { called, handler, promise } from './lib.js';
</script>

{#snippet s0_0(v155, v156)}<i>attribute {v155} {called(v156)}</i>{/snippet}<svelte:boundary onerror={handler('h')} failed={s0_0}>gone{await promise('a', false, 'a')}</svelte:boundary><svelte:boundary onerror={handler('h')}>{await promise('gone', true, 'gone')}{await promise('b', false, 'b')}{#snippet failed(v157, v158)}<i>own {v157} {called(v158)}</i>{/snippet}</svelte:boundary>
