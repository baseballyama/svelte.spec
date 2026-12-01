<script>
	import { onDestroy, onMount } from 'svelte';
	let { name, children } = $props();
	onMount(() => () => console.log(`${name} mount cleanup`));
	onDestroy(() => console.log(`${name} destroy`));
</script>

{@render children?.()}
