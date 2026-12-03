<script>
	import { fade } from 'svelte/transition';
	export const name = 'A';
</script>

<p out:fade={{ duration: 100 }}>A</p>
