<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import Child from './Child.svelte';
	let { label = 'first', fail = () => {} } = $props();
	export const api = { hydrate, unmount, Self };
	$effect.pre(() => {
		console.log(`${label} pre`);
		return () => console.log(`${label} pre teardown`);
	});
	$effect(() => {
		console.log(`${label} effect`);
		return () => console.log(`${label} effect teardown`);
	});
</script>

<p>root</p>
<Child {fail} />
