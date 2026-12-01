<script>
	import { getContext } from 'svelte';
</script>

<span>{getContext('given')} {getContext('added')}</span>
