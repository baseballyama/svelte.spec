<svelte:options customRenderer="./renderer.js" />
<script>
	import { getContext } from 'svelte';
	const message = getContext('message');
	const extra = getContext('extra');
</script>
<child>{message} / {extra}</child>
