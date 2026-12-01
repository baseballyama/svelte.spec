<script>
	import A from './A.svelte';

	export const element = A.element;
	export const load = () => import('./B.svelte');
</script>
