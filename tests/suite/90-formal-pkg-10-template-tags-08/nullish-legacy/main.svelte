<script>
	import { code } from './lib.js';
	import Prop from './Prop.svelte';
	import PropSpecifier from './PropSpecifier.svelte';
	import Implicit from './Implicit.svelte';
	import Updated from './Updated.svelte';
	import NotUpdated from './NotUpdated.svelte';
	import OtherUpdated from './OtherUpdated.svelte';
</script>

<svelte:boundary>
	<Prop />
	{#snippet failed(e)}<p>Prop: {code(e)}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<PropSpecifier />
	{#snippet failed(e)}<p>PropSpecifier: {code(e)}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<Implicit />
	{#snippet failed(e)}<p>Implicit: {code(e)}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<Updated />
	{#snippet failed(e)}<p>Updated: {code(e)}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<NotUpdated />
	{#snippet failed(e)}<p>NotUpdated: threw</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<OtherUpdated />
	{#snippet failed(e)}<p>OtherUpdated: threw</p>{/snippet}
</svelte:boundary>
