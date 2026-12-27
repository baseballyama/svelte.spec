<script>
	import { called, fail, promise, say } from './lib.js';
	import P1_1 from './P1_1.svelte';
	import P1_2 from './P1_2.svelte';
</script>

<svelte:boundary><b>{say('not evaluated')}</b>{fail('no')}<P1_1 />{#snippet pending()}{await promise('awaited', true, 'awaited')}{/snippet}</svelte:boundary><svelte:boundary><b>{say('not evaluated')}</b>{fail('no')}<P1_2 />{#snippet failed(v270, v271)}<i>failed {v270} {called(v271)}</i>{/snippet}{#snippet pending()}gone{fail('pending')}{/snippet}</svelte:boundary>
