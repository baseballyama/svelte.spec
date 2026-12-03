<script>
	import { getContext, hasContext } from 'svelte';
</script>

<p>{hasContext('k')} {getContext('given')}</p>
