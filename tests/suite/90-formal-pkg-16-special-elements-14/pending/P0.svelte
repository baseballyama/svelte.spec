<script>
	import { called, fail, handler, say } from './lib.js';
	import P0_1 from './P0_1.svelte';
	import P0_2 from './P0_2.svelte';
	import P0_3 from './P0_3.svelte';
	import P0_4 from './P0_4.svelte';
	import P0_5 from './P0_5.svelte';
</script>

a<svelte:boundary onerror={handler('h')}><b>{say('not evaluated')}</b>{fail('no')}<P0_1 />{#snippet pending()}<i>wait</i>{say('pending', () => '!')}{/snippet}</svelte:boundary><div>{#snippet s1_0()}attribute{/snippet}<svelte:boundary pending={s1_0}><b>{say('not evaluated')}</b>{fail('no')}<P0_2 /></svelte:boundary></div><svelte:boundary><b>{say('not evaluated')}</b>{fail('no')}<P0_3 />{#snippet failed(v258, v259)}<i>no {v258} {called(v259)}</i>{/snippet}{#snippet pending()}both{/snippet}</svelte:boundary><svelte:boundary><b>{say('not evaluated')}</b>{fail('no')}<P0_5 />{#snippet pending()}<svelte:boundary><b>{say('not evaluated')}</b>{fail('no')}<P0_4 />{#snippet pending()}nested{/snippet}</svelte:boundary>{/snippet}</svelte:boundary>
