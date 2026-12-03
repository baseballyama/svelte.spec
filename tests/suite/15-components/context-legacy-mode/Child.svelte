<script>
	import { getContext, hasContext } from 'svelte';
	const value = getContext('k');
</script>

<p>{value} {hasContext('k')} {hasContext('other')}</p>
