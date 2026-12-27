<script>
	import { v } from './values.svelte.js';
</script>

{@html v.a}<div>{@html v.a}</div><svg>{@html v.a}<g /></svg>{#if v.on}{@html v.a}{/if}
