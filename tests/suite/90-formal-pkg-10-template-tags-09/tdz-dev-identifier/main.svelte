<script>
	import Identifier from './Identifier.svelte';
	import IdentifierGiven from './IdentifierGiven.svelte';
	import Own from './Own.svelte';
</script>

<p>Identifier: <svelte:boundary><Identifier />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>IdentifierGiven: <svelte:boundary><IdentifierGiven />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>Own: <svelte:boundary><Own />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
