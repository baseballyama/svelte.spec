<script>
	import Later from './Later.svelte';
	import LaterPattern from './LaterPattern.svelte';
	import InExpression from './InExpression.svelte';
	import InPattern from './InPattern.svelte';
	import ComputedKey from './ComputedKey.svelte';
	import ShadowsOuter from './ShadowsOuter.svelte';
	import PatternDefault from './PatternDefault.svelte';
	import Missing from './Missing.svelte';
	import NotEvaluated from './NotEvaluated.svelte';
	import NotEvaluatedNull from './NotEvaluatedNull.svelte';
	import ShortCircuit from './ShortCircuit.svelte';
	import Earlier from './Earlier.svelte';
</script>

<p>Later: <svelte:boundary><Later />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>LaterPattern: <svelte:boundary><LaterPattern />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>InExpression: <svelte:boundary><InExpression />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>InPattern: <svelte:boundary><InPattern />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>ComputedKey: <svelte:boundary><ComputedKey />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>ShadowsOuter: <svelte:boundary><ShadowsOuter />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>PatternDefault: <svelte:boundary><PatternDefault />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>Missing: <svelte:boundary><Missing />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>NotEvaluated: <svelte:boundary><NotEvaluated />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>NotEvaluatedNull: <svelte:boundary><NotEvaluatedNull />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>ShortCircuit: <svelte:boundary><ShortCircuit />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>Earlier: <svelte:boundary><Earlier />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
