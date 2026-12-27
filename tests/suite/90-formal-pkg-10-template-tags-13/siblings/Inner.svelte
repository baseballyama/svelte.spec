<script>
	import { v } from './values.svelte.js';
</script>

{@html v.a}{#if v.on}{@html v.b}{/if}
