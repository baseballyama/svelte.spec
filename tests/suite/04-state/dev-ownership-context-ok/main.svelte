<script>
	import { setContext } from 'svelte';
	import Sub from './Sub.svelte';

	let list = $state([]);
	setContext('list', list);
</script>

<Sub />
