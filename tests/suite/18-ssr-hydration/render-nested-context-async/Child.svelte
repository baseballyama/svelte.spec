<script>
	import { getContext, hasContext } from 'svelte';
</script>

<p>{hasContext('foo')} {hasContext('given')} {getContext('own') ?? 'none'}</p>
