<script module>
	import { page } from './page.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
</script>

<script>
	export const get = () => ({ page, C1, C2, C4 });
</script>
