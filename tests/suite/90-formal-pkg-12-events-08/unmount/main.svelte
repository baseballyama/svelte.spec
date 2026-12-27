<script module>
	import { page } from './page.svelte.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';
</script>

<script>
	export const get = () => ({ page, C1, C3, C5 });
</script>
