<script>
	import { getContext, setContext } from 'svelte';
	import Show from './Show.svelte';
	const before = getContext('k');
	setContext('k', 'inner');
	const after = getContext('k');
</script>

<i>{before} {after}</i>
<Show />
