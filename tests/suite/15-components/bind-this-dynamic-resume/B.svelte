<script>
	import { fade } from 'svelte/transition';
	export const name = 'B';
</script>

<p out:fade={{ duration: 100 }}>B</p>
