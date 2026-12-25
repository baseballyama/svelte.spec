<svelte:options runes />

<script>
	import { t, fail } from './h.js';
</script>

{'i'}{fail(t('thrown', 'E'))}
