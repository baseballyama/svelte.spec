<script>
	import { f, handler, number, source, str } from './lib.svelte.js';
</script>

<svelte:boundary onerror={null} failed={false}><p>p</p>{#snippet s2_0(error, reset)}<i>no {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h', { error: 'again' })} failed={s2_0}>{#if true}{f('t', source.a, '1')}{/if}</svelte:boundary></svelte:boundary>
