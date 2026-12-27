<script>
	import { called, handler, say } from './lib.js';
	import P1_1 from './P1_1.svelte';
	import P1_2 from './P1_2.svelte';
</script>

<svelte:boundary><b>gone</b><svelte:boundary>gone<svelte:boundary>gone<svelte:boundary onerror={handler('h')}><u>gone</u><P1_1 />{say('not evaluated')}</svelte:boundary></svelte:boundary>gone{#snippet failed(v62, v63)}<i>around0 {v62} {called(v63)}</i>{/snippet}</svelte:boundary><svelte:boundary>gone<svelte:boundary onerror={handler('h')}>gone<svelte:boundary onerror={handler('h')}><u>gone</u><P1_2 />{say('not evaluated')}</svelte:boundary></svelte:boundary>gone{#snippet failed(v70, v71)}<i>around1 {v70} {called(v71)}</i>{/snippet}</svelte:boundary><svelte:boundary>kept</svelte:boundary>{#snippet failed(v74, v75)}<i>outer {v74} {called(v75)}</i>{/snippet}</svelte:boundary>
