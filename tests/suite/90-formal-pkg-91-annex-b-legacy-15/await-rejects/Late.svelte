<svelte:options runes />

<script>
	import { text, fail, promise } from './h.js';
	const v0 = await promise(0);
	fail(text('late ') + text(v0));
</script>

<p>{v0}</p>
