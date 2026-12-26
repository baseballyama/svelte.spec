<script>
	import Let from './Let.svelte';
	import ConstUndefined from './ConstUndefined.svelte';
	import Import from './Import.svelte';
	import FunctionDeclaration from './FunctionDeclaration.svelte';
	import ClassDeclaration from './ClassDeclaration.svelte';
	import Parentheses from './Parentheses.svelte';
	import TagConst from './TagConst.svelte';
</script>

<svelte:boundary>
	<Let />
	{#snippet failed(e)}<p>Let: threw</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<ConstUndefined />
	{#snippet failed(e)}<p>ConstUndefined: threw</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<Import />
	{#snippet failed(e)}<p>Import: threw</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<FunctionDeclaration />
	{#snippet failed(e)}<p>FunctionDeclaration: threw</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<ClassDeclaration />
	{#snippet failed(e)}<p>ClassDeclaration: threw</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<Parentheses />
	{#snippet failed(e)}<p>Parentheses: threw</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<TagConst />
	{#snippet failed(e)}<p>TagConst: threw</p>{/snippet}
</svelte:boundary>
