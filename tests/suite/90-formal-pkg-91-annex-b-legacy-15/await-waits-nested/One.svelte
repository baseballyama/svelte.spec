<svelte:options runes />

<script>
	import { promise } from './h.js';
	const v0 = await promise(0);
</script>

<p>{v0}</p>
