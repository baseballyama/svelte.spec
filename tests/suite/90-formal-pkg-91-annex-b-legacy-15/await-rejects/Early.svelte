<svelte:options runes />

<script>
	import { fail, promise } from './h.js';
	fail('early');
	const v0 = await promise(0);
</script>

<p>{v0}</p>
