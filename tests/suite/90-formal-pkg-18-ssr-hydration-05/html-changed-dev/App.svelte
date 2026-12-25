<script>
	import { script } from './run.js';
	import { v } from './values.svelte.js';
	import C1 from './C1.svelte';
	script('root');
</script>

<div>{@html v.a}</div>{@html v.same}<C1 />{#if v.yes}{@html v.a}{:else}{@html v.b}{/if}
