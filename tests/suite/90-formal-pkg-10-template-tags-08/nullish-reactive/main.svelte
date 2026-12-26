<script>
	import { code } from './lib.js';
	import Member from './Member.svelte';
	import MemberOfSnippet from './MemberOfSnippet.svelte';
	import Global from './Global.svelte';
	import Prop from './Prop.svelte';
	import PropDefault from './PropDefault.svelte';
	import State from './State.svelte';
	import Derived from './Derived.svelte';
	import Item from './Item.svelte';
	import Const from './Const.svelte';
	import Parameter from './Parameter.svelte';
	import TagState from './TagState.svelte';
	import TagDerived from './TagDerived.svelte';
	import Conditional from './Conditional.svelte';
	import ChainInParentheses from './ChainInParentheses.svelte';
	import ChainInArgument from './ChainInArgument.svelte';
	import Shadowed from './Shadowed.svelte';
</script>

<svelte:boundary>
	<Member />
	{#snippet failed(e)}<p>Member: {code(e)}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<MemberOfSnippet />
	{#snippet failed(e)}<p>MemberOfSnippet: {code(e)}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<Global />
	{#snippet failed(e)}<p>Global: {code(e)}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<Prop />
	{#snippet failed(e)}<p>Prop: {code(e)}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<PropDefault />
	{#snippet failed(e)}<p>PropDefault: {code(e)}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<State />
	{#snippet failed(e)}<p>State: {code(e)}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<Derived />
	{#snippet failed(e)}<p>Derived: {code(e)}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<Item />
	{#snippet failed(e)}<p>Item: {code(e)}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<Const />
	{#snippet failed(e)}<p>Const: {code(e)}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<Parameter />
	{#snippet failed(e)}<p>Parameter: {code(e)}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<TagState />
	{#snippet failed(e)}<p>TagState: {code(e)}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<TagDerived />
	{#snippet failed(e)}<p>TagDerived: {code(e)}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<Conditional />
	{#snippet failed(e)}<p>Conditional: {code(e)}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<ChainInParentheses />
	{#snippet failed(e)}<p>ChainInParentheses: {code(e)}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<ChainInArgument />
	{#snippet failed(e)}<p>ChainInArgument: {code(e)}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<Shadowed />
	{#snippet failed(e)}<p>Shadowed: {code(e)}</p>{/snippet}
</svelte:boundary>
