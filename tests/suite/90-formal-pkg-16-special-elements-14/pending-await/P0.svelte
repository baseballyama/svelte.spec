<script>
	import { called, fail, promise, say } from './lib.js';
	import P0_1 from './P0_1.svelte';
</script>

<svelte:boundary>{await promise('no', false, 'no')}{await promise('no', true, 'no')}<b>{say('not evaluated')}</b>{fail('no')}<P0_1 />{#snippet pending()}<i>wait</i>{/snippet}</svelte:boundary><div><svelte:boundary>{await promise('no', false, 'no')}{#snippet failed(v266, v267)}<i>no {v266} {called(v267)}</i>{/snippet}{#snippet pending()}both{/snippet}</svelte:boundary></div>
