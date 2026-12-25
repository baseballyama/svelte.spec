<script>
	import { script } from './run.js';
	import { v } from './values.svelte.js';
	const uid = $props.id();
	script('c', uid);
</script>

{v.a}<u>{uid}</u>
