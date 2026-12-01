<script>
	import { getContext, setContext } from 'svelte';
	import Foo from './Foo.svelte';
	setContext('k', 'main');
	let n = $state(0);
</script>

<button onclick={() => n++}>inc</button>
<span>{getContext('k')}</span>
<Foo>
	{#snippet extra()}<i>{n} {getContext('k')}</i>{/snippet}
	<b>{n} {getContext('k')}</b>
</Foo>
