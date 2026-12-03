<script>
	import { getContext, hasContext } from 'svelte';
</script>

<span>{hasContext('foo')} {getContext('given')}</span>
