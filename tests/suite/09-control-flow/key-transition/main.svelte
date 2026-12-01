<script>
	import { fade } from 'svelte/transition';

	let n = $state(1);
</script>

<button onclick={() => n++}>next</button>
<output>{#key n}<p transition:fade={{ duration: 100 }}>{n}</p>{/key}</output>
