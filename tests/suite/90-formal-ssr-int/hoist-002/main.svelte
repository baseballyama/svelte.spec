<script>
	import A from './A.svelte';

	// the head before hydration (in hydrate mode, the server's head content)
	export const pre = typeof document === 'undefined' ? [] : [...document.head.querySelectorAll('meta[name]')];
</script>

<A />
<A />
