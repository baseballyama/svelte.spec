<script>
	import Later from './Later.svelte';
	import Identifier from './Identifier.svelte';
	import LaterPattern from './LaterPattern.svelte';
	import InPattern from './InPattern.svelte';
	import Update from './Update.svelte';
	import NotEvaluated from './NotEvaluated.svelte';
	import NotEvaluatedNull from './NotEvaluatedNull.svelte';
	import ShortCircuit from './ShortCircuit.svelte';
	import Earlier from './Earlier.svelte';
</script>

<p>Later: <svelte:boundary><Later />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>Identifier: <svelte:boundary><Identifier />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>LaterPattern: <svelte:boundary><LaterPattern />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>InPattern: <svelte:boundary><InPattern />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>Update: <svelte:boundary><Update />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>NotEvaluated: <svelte:boundary><NotEvaluated />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>NotEvaluatedNull: <svelte:boundary><NotEvaluatedNull />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>ShortCircuit: <svelte:boundary><ShortCircuit />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>Earlier: <svelte:boundary><Earlier />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
