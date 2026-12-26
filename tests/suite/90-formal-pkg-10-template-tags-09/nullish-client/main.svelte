<script>
	import ObjectMissing from './ObjectMissing.svelte';
	import ObjectNull from './ObjectNull.svelte';
	import ArrayMissing from './ArrayMissing.svelte';
	import ArrayNull from './ArrayNull.svelte';
	import InnerDefault from './InnerDefault.svelte';
	import ObjectRest from './ObjectRest.svelte';
	import ArrayRest from './ArrayRest.svelte';
	import Nested from './Nested.svelte';
	import NestedNull from './NestedNull.svelte';
	import DefaultNull from './DefaultNull.svelte';
	import DefaultNotForNull from './DefaultNotForNull.svelte';
	import Number from './Number.svelte';
	import Default from './Default.svelte';
	import EmptyArray from './EmptyArray.svelte';
</script>

<p>ObjectMissing: <svelte:boundary><ObjectMissing />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>ObjectNull: <svelte:boundary><ObjectNull />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>ArrayMissing: <svelte:boundary><ArrayMissing />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>ArrayNull: <svelte:boundary><ArrayNull />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>InnerDefault: <svelte:boundary><InnerDefault />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>ObjectRest: <svelte:boundary><ObjectRest />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>ArrayRest: <svelte:boundary><ArrayRest />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>Nested: <svelte:boundary><Nested />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>NestedNull: <svelte:boundary><NestedNull />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>DefaultNull: <svelte:boundary><DefaultNull />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>DefaultNotForNull: <svelte:boundary><DefaultNotForNull />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>Number: <svelte:boundary><Number />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>Default: <svelte:boundary><Default />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>EmptyArray: <svelte:boundary><EmptyArray />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
