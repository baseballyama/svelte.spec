<script>
	import { getContext, setContext } from 'svelte';
	import C from './C.svelte';
	setContext('a', 'outer');
	const d = $derived(getContext('a'));
</script>

<C get={() => d} />
