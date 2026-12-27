<script>
	import { promise, say } from './lib.js';
</script>

<svelte:boundary><b>{await promise('one', true, 'one')}</b>{#snippet pending()}<i>wait</i>{/snippet}</svelte:boundary><svelte:boundary><b>{#if true}{say('at once')}{/if}</b>{#snippet pending()}<i>wait</i>{/snippet}</svelte:boundary>
