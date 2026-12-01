<script>
	import Child, { calls } from './Child.svelte';

	export const info = { element: Child.element, calls };
</script>
