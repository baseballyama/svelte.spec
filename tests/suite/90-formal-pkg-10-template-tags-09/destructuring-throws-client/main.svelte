<script>
	import Default from './Default.svelte';
	import DefaultUnbound from './DefaultUnbound.svelte';
	import DefaultOfPattern from './DefaultOfPattern.svelte';
	import NestedObject from './NestedObject.svelte';
	import NestedDefault from './NestedDefault.svelte';
	import NestedNull from './NestedNull.svelte';
	import Element from './Element.svelte';
	import ComputedKey from './ComputedKey.svelte';
	import RestAfterKey from './RestAfterKey.svelte';
	import DefaultGiven from './DefaultGiven.svelte';
	import DefaultOfPatternGiven from './DefaultOfPatternGiven.svelte';
	import NestedObjectGiven from './NestedObjectGiven.svelte';
	import NestedDefaultGiven from './NestedDefaultGiven.svelte';
	import ElementGiven from './ElementGiven.svelte';
</script>

<p>Default: <svelte:boundary><Default />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>DefaultUnbound: <svelte:boundary><DefaultUnbound />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>DefaultOfPattern: <svelte:boundary><DefaultOfPattern />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>NestedObject: <svelte:boundary><NestedObject />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>NestedDefault: <svelte:boundary><NestedDefault />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>NestedNull: <svelte:boundary><NestedNull />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>Element: <svelte:boundary><Element />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>ComputedKey: <svelte:boundary><ComputedKey />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>RestAfterKey: <svelte:boundary><RestAfterKey />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>DefaultGiven: <svelte:boundary><DefaultGiven />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>DefaultOfPatternGiven: <svelte:boundary><DefaultOfPatternGiven />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>NestedObjectGiven: <svelte:boundary><NestedObjectGiven />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>NestedDefaultGiven: <svelte:boundary><NestedDefaultGiven />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>ElementGiven: <svelte:boundary><ElementGiven />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
