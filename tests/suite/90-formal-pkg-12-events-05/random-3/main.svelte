<script module>
	import { page } from './page.svelte.js';
	import C1 from './C1.svelte';
	import C10 from './C10.svelte';
</script>

<script>
	export const get = () => ({ page, C1, C10 });
</script>
