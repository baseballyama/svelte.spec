<script module>
	import { page } from './page.svelte.js';
	import C1 from './C1.svelte';
	import C6 from './C6.svelte';
</script>

<script>
	export const get = () => ({ page, C1, C6 });
</script>
