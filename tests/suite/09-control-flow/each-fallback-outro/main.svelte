<script>
	import { fade } from 'svelte/transition';

	let items = $state([]);
</script>

<button onclick={() => (items = ['a'])}>add</button>
<output>{#each items as item}<p>{item}</p>{:else}<i out:fade={{ duration: 100 }}>empty</i>{/each}</output>
