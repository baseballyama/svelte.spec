<script>
	import { fade } from 'svelte/transition';
</script>

<p transition:fade|global={{ duration: 100 }}>child</p>
