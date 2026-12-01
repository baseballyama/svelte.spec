<script>
	import { getContext } from 'svelte';
</script>

<span>{getContext('a')} {getContext('added')}</span>
