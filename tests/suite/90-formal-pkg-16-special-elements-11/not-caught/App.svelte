<script>
	import { f, handler, log, source, str } from './lib.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
</script>

<button data-code onclick={() => log(f('click0', { boom: [0, '1', 'click0!'] }, () => source.b))}>b</button><C1 /><svelte:boundary onerror={handler('h')}>{#snippet failed(error)}<i>no {str(error)}</i>{/snippet}<button data-code onclick={() => log(f('click1', { boom: [0, '1', 'click1!'] }, () => source.b))}>{#if true}{f('t', {}, () => source.a, () => source.b)}{/if}</button><C2 />{#if true}{f('u', { boom: [0, '2', 'u!'] }, () => source.a)}{/if}</svelte:boundary>
