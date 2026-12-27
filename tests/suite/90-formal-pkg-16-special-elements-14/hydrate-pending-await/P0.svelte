<script>
	import { handler, name, promise, record, say } from './lib.js';
</script>

<svelte:boundary><b>{await promise('one', true, 'one')}</b><u>{await promise('two', true, 'two')}</u>{#snippet pending()}<i>wait</i>{/snippet}</svelte:boundary><svelte:boundary><b>{#if true}{say('at once')}{/if}</b>{#snippet pending()}<i>wait</i>{/snippet}</svelte:boundary><svelte:boundary><svelte:boundary><b>{await promise('three', true, 'one')}</b>{#snippet pending()}<i>wait</i>{/snippet}</svelte:boundary><u>inner is pending</u>{#snippet pending()}<i>wait</i>{/snippet}</svelte:boundary><svelte:boundary onerror={handler('h')}><b>{await promise('no', false, 'no')}</b>{#snippet failed(v404, v405)}<i>failed {name(v404)}{#if true}{record(v404, v405)}{/if}</i>{/snippet}{#snippet pending()}<i>wait</i>{/snippet}</svelte:boundary>
