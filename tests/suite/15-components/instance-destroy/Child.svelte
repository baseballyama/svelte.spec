<script>
	import { onDestroy } from 'svelte';
	let { name } = $props();
	$effect(() => () => console.log(`${name} effect teardown`));
	onDestroy(() => console.log(`${name} destroy`));
</script>

<p>{name}</p>
