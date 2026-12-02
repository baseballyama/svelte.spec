<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	import Child from './Child.svelte';
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<svelte:window onclick={() => console.log('window')} />
<svelte:document onclick={() => console.log('document')} />
<svelte:body onclick={() => console.log('body')} />

<p>root</p>
<Child />
