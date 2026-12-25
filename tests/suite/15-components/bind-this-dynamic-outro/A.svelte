<script>
	import { fade } from 'svelte/transition';

	export const name = 'a';
</script>

<p out:fade={{ duration: 100 }}>a</p>
