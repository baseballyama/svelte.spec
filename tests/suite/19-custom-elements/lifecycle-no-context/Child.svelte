<svelte:options customElement="ce-t-no-context" />

<script>
	import { getContext, hasContext } from 'svelte';
</script>

<p>{String(getContext('key'))} {hasContext('key')}</p>
